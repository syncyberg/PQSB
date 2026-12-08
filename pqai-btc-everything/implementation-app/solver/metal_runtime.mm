/* metal_runtime.mm: the Metal side of search_metal (metal_shim.h). Buffers in shared storage; the kernels of
 * search.metal, from search.metallib next to the program when build.sh made one with `xcrun metal`, or else compiled
 * from the source built into the program (search_metal_src.inc) when it starts; one dispatch a launch, waited for.
 * Objective-C++ is kept to this file, so that search.cu is compiled as plain C++. */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <mach-o/dyld.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <string>
#include <vector>

#include "search_metal_src.inc"                  /* static const char QSB_METAL_SRC[]: search.metal and its headers */

static id<MTLDevice> dev;
static id<MTLCommandQueue> queue;
static id<MTLLibrary> lib;
static NSMutableDictionary<NSString *, id<MTLComputePipelineState>> *pipes;

struct Buf { void *p; id<MTLBuffer> b; };
static std::vector<Buf> bufs;

static void fail(const char *what, NSError *err) {
    fprintf(stderr, "search: Metal: %s%s%s\n", what, err ? ": " : "", err ? err.localizedDescription.UTF8String : "");
    exit(3);
}

static double seconds() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void init() {
    if (dev) return;
    dev = MTLCreateSystemDefaultDevice();
    if (!dev) fail("no GPU", nil);
    queue = [dev newCommandQueue];
    pipes = [NSMutableDictionary dictionary];
    double t0 = seconds();
    NSError *err = nil;
    char exe[4096];
    uint32_t size = sizeof exe;
    std::string dir = _NSGetExecutablePath(exe, &size) == 0 ? std::string(exe) : std::string(".");
    dir = dir.substr(0, dir.find_last_of('/') + 1);
    NSString *path = [NSString stringWithUTF8String:(dir + "search.metallib").c_str()];
    const char *from;
    if ([[NSFileManager defaultManager] fileExistsAtPath:path]) {
        lib = [dev newLibraryWithURL:[NSURL fileURLWithPath:path] error:&err];
        if (!lib) fail("loading search.metallib", err);
        from = "search.metallib";
    } else {
        lib = [dev newLibraryWithSource:[NSString stringWithUTF8String:QSB_METAL_SRC] options:[MTLCompileOptions new] error:&err];
        if (!lib) fail("compiling search.metal", err);
        from = "search.metal, compiled at start";
    }
    fprintf(stderr, "Metal: %s; kernels from %s in %.2f s\n", dev.name.UTF8String, from, seconds() - t0);
}

static id<MTLComputePipelineState> pipe(const char *name) {
    init();
    NSString *key = [NSString stringWithUTF8String:name];
    id<MTLComputePipelineState> ps = pipes[key];
    if (ps) return ps;
    id<MTLFunction> fn = [lib newFunctionWithName:key];
    if (!fn) { fprintf(stderr, "search: Metal: no kernel %s\n", name); exit(3); }
    NSError *err = nil;
    ps = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!ps) fail(name, err);
    pipes[key] = ps;
    return ps;
}

static id<MTLBuffer> buffer_of(const void *p) {
    for (auto &b : bufs) if (b.p == p) return b.b;
    fprintf(stderr, "search: Metal: a pointer that is not a buffer's start\n");
    exit(3);
}

/* threads a threadgroup: 32, one SIMD group, unless QSB_METAL_GROUP says otherwise (for tuning). On the M3, 32 beat 256
 * by 1 to 2.5 percent in every mode, three rounds each; 64 to 1024 were no better than 256. */
static NSUInteger group_of(id<MTLComputePipelineState> ps) {
    NSUInteger g = ps.maxTotalThreadsPerThreadgroup < 32 ? ps.maxTotalThreadsPerThreadgroup : 32;
    const char *env = getenv("QSB_METAL_GROUP");
    if (env && atoi(env) > 0) g = (NSUInteger)atoi(env) < ps.maxTotalThreadsPerThreadgroup ? (NSUInteger)atoi(env) : ps.maxTotalThreadsPerThreadgroup;
    return g;
}

static void dispatch(id<MTLComputePipelineState> ps, void (^bind)(id<MTLComputeCommandEncoder>), NSUInteger threads) {
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:ps];
    bind(enc);
    [enc dispatchThreads:MTLSizeMake(threads, 1, 1) threadsPerThreadgroup:MTLSizeMake(group_of(ps), 1, 1)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    if (cb.status != MTLCommandBufferStatusCompleted) fail("the GPU's work did not complete", cb.error);
}

extern "C" void *qsb_mtl_alloc(size_t n) {
    init();
    id<MTLBuffer> b = [dev newBufferWithLength:n options:MTLResourceStorageModeShared];
    if (!b) return NULL;
    memset(b.contents, 0, n);
    bufs.push_back({b.contents, b});
    return b.contents;
}

extern "C" void qsb_mtl_free(void *p) {
    for (size_t i = 0; i < bufs.size(); i++)
        if (bufs[i].p == p) { bufs.erase(bufs.begin() + (long)i); return; }
}

/* The GPU's layout of a job struct against the host's: the size, then the offset of every field. */
extern "C" void qsb_mtl_check_layout(const char *probe, const char *what, const uint64_t *host, int n) {
    id<MTLComputePipelineState> ps = pipe(probe);
    id<MTLBuffer> job = [dev newBufferWithLength:(NSUInteger)host[0] options:MTLResourceStorageModeShared];
    id<MTLBuffer> out = [dev newBufferWithLength:(NSUInteger)n * 8 options:MTLResourceStorageModeShared];
    dispatch(ps, ^(id<MTLComputeCommandEncoder> e) { [e setBuffer:job offset:0 atIndex:0]; [e setBuffer:out offset:0 atIndex:1]; }, 1);
    const uint64_t *gpu = (const uint64_t *)out.contents;
    for (int i = 0; i < n; i++)
        if (gpu[i] != host[i]) {
            fprintf(stderr, "search: Metal: the layout of %s differs at entry %d: host %llu, GPU %llu\n", what, i,
                    (unsigned long long)host[i], (unsigned long long)gpu[i]);
            exit(3);
        }
    fprintf(stderr, "Metal: %s laid out as on the host, %llu bytes, %d fields\n", what, (unsigned long long)host[0], n - 1);
}

/* A launch on the GPU, its hits in buffers of its own. */
struct Flight {
    bool on;
    const char *kernel;
    const void *job, *aux;
    uint64_t base;
    uint32_t count, run, threads;
    id<MTLCommandBuffer> cb;
    id<MTLBuffer> cnt, hits;
};
static Flight ahead;                         /* the launch after the last one, started before it was asked for */

static void start(Flight &f, NSUInteger hit_bytes) {
    struct { uint64_t base; uint32_t count, run; } args = {f.base, f.count, f.run};
    id<MTLComputePipelineState> ps = pipe(f.kernel);
    if (!f.cnt) f.cnt = [dev newBufferWithLength:4 options:MTLResourceStorageModeShared];
    if (!f.hits || f.hits.length < hit_bytes) f.hits = [dev newBufferWithLength:hit_bytes options:MTLResourceStorageModeShared];
    *(uint32_t *)f.cnt.contents = 0;
    id<MTLBuffer> bj = buffer_of(f.job), bx = f.aux ? buffer_of(f.aux) : nil;
    f.cb = [queue commandBuffer];
    id<MTLComputeCommandEncoder> e = [f.cb computeCommandEncoder];
    [e setComputePipelineState:ps];
    [e setBuffer:bj offset:0 atIndex:0];
    [e setBytes:&args length:sizeof(args) atIndex:1];
    [e setBuffer:f.cnt offset:0 atIndex:2];
    [e setBuffer:f.hits offset:0 atIndex:3];
    if (bx) [e setBuffer:bx offset:0 atIndex:4];
    [e dispatchThreads:MTLSizeMake(f.threads, 1, 1) threadsPerThreadgroup:MTLSizeMake(group_of(ps), 1, 1)];
    [e endEncoding];
    [f.cb commit];
    f.on = true;
}

static void finish(Flight &f) {
    [f.cb waitUntilCompleted];
    if (f.cb.status != MTLCommandBufferStatusCompleted) fail("the GPU's work did not complete", f.cb.error);
    f.on = false;
}

/* Before the host writes a buffer: the launch started ahead may read it, so it is waited for and dropped. */
extern "C" void qsb_mtl_before_write(const void *p) {
    if (ahead.on && (p == ahead.job || p == ahead.aux)) finish(ahead);
}

/* One launch, waited for; its hits are copied to hit_cnt and hits. When end is not 0, the tries from base + count on
 * are a launch of the same size, and that launch fits below end, it is started before this one is waited for: the
 * GPU then has the next launch while the host reads this one's hits. The next call takes it only when it asks for
 * exactly that launch; otherwise it is dropped. */
extern "C" void qsb_mtl_launch(const char *kernel, const void *job, uint64_t base, uint32_t count, uint32_t run,
                               uint32_t threads, uint32_t *hit_cnt, uint64_t *hits, const void *aux, uint64_t end) {
    if (!count || !threads) return;
    static Flight slot[2];
    NSUInteger hit_bytes = buffer_of(hits).length;
    Flight *cur;
    if (ahead.on && !strcmp(ahead.kernel, kernel) && ahead.job == job && ahead.aux == aux && ahead.base == base &&
        ahead.count == count && ahead.run == run && ahead.threads == threads) {
        cur = ahead.cnt == slot[0].cnt ? &slot[0] : &slot[1];
        *cur = ahead;
        ahead.on = false;
    } else {
        if (ahead.on) finish(ahead);
        cur = &slot[0];
        cur->kernel = kernel; cur->job = job; cur->aux = aux; cur->base = base;
        cur->count = count; cur->run = run; cur->threads = threads;
        start(*cur, hit_bytes);
    }
    if (end && base + 2 * (uint64_t)count <= end) {
        Flight *nx = cur == &slot[0] ? &slot[1] : &slot[0];
        nx->kernel = kernel; nx->job = job; nx->aux = aux; nx->base = base + count;
        nx->count = count; nx->run = run; nx->threads = threads;
        start(*nx, hit_bytes);
        ahead = *nx;
    }
    finish(*cur);
    uint32_t n = *(uint32_t *)cur->cnt.contents;
    *hit_cnt = n;
    NSUInteger bytes = (NSUInteger)n * 16 < hit_bytes ? (NSUInteger)n * 16 : hit_bytes;
    memcpy(hits, cur->hits.contents, bytes);
}
