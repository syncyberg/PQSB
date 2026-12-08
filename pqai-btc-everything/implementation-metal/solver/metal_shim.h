/* metal_shim.h: lets the host code of search.cu and four_host.h run on an Apple GPU through Metal (search_metal).
 *
 * search_metal.cpp includes this header, then search.cu with QSB_HOST_BUILD, so search.cu's host code compiles as for
 * the CPU build. This header takes the place of host_shim.h (it defines the same include guard) and changes two things:
 *   - device memory is Metal buffers in shared storage (metal_runtime.mm): on Apple silicon the CPU and the GPU use the
 *     same memory, so cudaMemcpy is memcpy into the buffer;
 *   - QSB_LAUNCH runs the kernel of the same name in search.metal on the GPU. The legacy modes 5 and 6 are not ported:
 *     a launch of one of them stops the run with a message.
 * Before a kernel's first launch, the GPU's layout of its job (the size and the offset of every field) is compared
 * with the host's, and the run stops if any differs.
 */
#ifndef QSB_HOST_SHIM_H
#define QSB_HOST_SHIM_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* As in host_shim.h: search.cu's kernels are still compiled as C++ functions, never called. */
#define __device__
#define __global__
#define __constant__ static const
#define __forceinline__ inline
#define __noinline__ __attribute__((noinline))

static inline uint64_t __umul64hi(uint64_t a, uint64_t b) { return (uint64_t)(((unsigned __int128)a * b) >> 64); }

struct qsb_dim { unsigned x; };
static thread_local qsb_dim blockIdx, threadIdx, blockDim;
static int qsb_host_threads = 1;             /* set from --threads by search.cu's main; the GPU does not use it */

/* ---- metal_runtime.mm */
extern "C" {
void *qsb_mtl_alloc(size_t n);
void qsb_mtl_free(void *p);
void qsb_mtl_check_layout(const char *probe, const char *what, const uint64_t *host, int n);
void qsb_mtl_launch(const char *kernel, const void *job, uint64_t base, uint32_t count, uint32_t run, uint32_t threads,
                    uint32_t *hit_cnt, uint64_t *hits);
}

/* ---- the CUDA runtime calls the solver makes */
typedef int cudaError_t;
enum { cudaSuccess = 0, cudaMemcpyHostToDevice = 1, cudaMemcpyDeviceToHost = 2, cudaLimitStackSize = 0 };
static inline cudaError_t cudaMalloc(void **p, size_t n) { *p = qsb_mtl_alloc(n ? n : 1); return *p ? cudaSuccess : 2; }
static inline cudaError_t cudaFree(void *p) { qsb_mtl_free(p); return cudaSuccess; }
static inline cudaError_t cudaMemcpy(void *dst, const void *src, size_t n, int) { memcpy(dst, src, n); return cudaSuccess; }
static inline cudaError_t cudaDeviceSynchronize() { return cudaSuccess; }   /* every launch waits for the GPU */
static inline cudaError_t cudaGetLastError() { return cudaSuccess; }        /* a GPU error stops the run in the launch */
static inline cudaError_t cudaSetDevice(int) { return cudaSuccess; }
static inline cudaError_t cudaDeviceSetLimit(int, size_t) { return cudaSuccess; }
static inline const char *cudaGetErrorString(cudaError_t) { return "Metal build"; }
static inline uint32_t atomicAdd(uint32_t *p, uint32_t v) { return __sync_fetch_and_add(p, v); }

/* ---- launches: QSB_LAUNCH(kernel, grid, block, ...) calls qsb_launch_<kernel>(...); grid and block are CUDA's */
#define QSB_LAUNCH(kernel, grid, block, ...) qsb_launch_##kernel(__VA_ARGS__)

template <class J> static void qsb_check_devjob() {
    static int done = 0;
    if (done) return;
    const uint64_t host[] = {
        sizeof(J), offsetof(J, mode), offsetof(J, g_count), offsetof(J, g_start), offsetof(J, g_floor),
        offsetof(J, p_n), offsetof(J, p_shared), offsetof(J, p_ntarg), offsetof(J, p_banked), offsetof(J, p_C),
        offsetof(J, p_B), offsetof(J, p_chain), offsetof(J, p_half), offsetof(J, p_ndig), offsetof(J, c_x),
        offsetof(J, c_y), offsetof(J, p_kinv), offsetof(J, p_s0), offsetof(J, p_targ), offsetof(J, p_tid),
        offsetof(J, g_blocks), offsetof(J, g_lock), offsetof(J, g_skip), offsetof(J, g_mid), offsetof(J, g_pre),
        offsetof(J, g_w), offsetof(J, g_bound)};
    qsb_mtl_check_layout("layout_devjob", "DevJob", host, (int)(sizeof(host) / sizeof(host[0])));
    done = 1;
}

template <class J> static void qsb_check_foursub() {
    static int done = 0;
    if (done) return;
    const uint64_t host[] = {
        sizeof(J), offsetof(J, z0), offsetof(J, bound), offsetof(J, floor_), offsetof(J, targ), offsetof(J, n_targ),
        offsetof(J, n_pos), offsetof(J, picks), offsetof(J, base_len), offsetof(J, cofs), offsetof(J, q),
        offsetof(J, n_post), offsetof(J, pad), offsetof(J, pos), offsetof(J, mid), offsetof(J, mid_at),
        offsetof(J, binom), offsetof(J, bw), offsetof(J, post_kw), offsetof(J, full_kw), offsetof(J, base)};
    qsb_mtl_check_layout("layout_foursub", "FourSubJob", host, (int)(sizeof(host) / sizeof(host[0])));
    done = 1;
}

/* mode 4 */
template <class J> static void qsb_launch_kernel_pool(J *job, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    qsb_check_devjob<J>();
    qsb_mtl_launch("kernel_pool", job, base, count, 1, count, hit_cnt, hits);
}

/* mode 7 */
template <class J> static void qsb_launch_kernel_four_nonce(J *job, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    qsb_check_devjob<J>();
    qsb_mtl_launch("kernel_four_nonce", job, base, count, 1, count, hit_cnt, hits);
}

/* mode 8: one kernel for each number of deletions, a thread for every `run` ranks */
template <class J> static void qsb_launch_kernel_four_subset(J *job, uint64_t base, uint32_t count, uint32_t run, uint32_t picks,
                                                            uint32_t *hit_cnt, uint64_t *hits) {
    qsb_check_foursub<J>();
    char name[32];
    snprintf(name, sizeof name, "kernel_four_subset_%u", picks);
    qsb_mtl_launch(name, job, base, count, run, (count + run - 1) / run, hit_cnt, hits);
}

template <class... A> static void qsb_not_ported(const char *what, A...) {
    fprintf(stderr, "search: %s is not in the Metal build: it runs modes 4, 7 and 8\n", what);
    exit(2);
}
template <class... A> static void qsb_launch_kernel_nonce(A... a) { qsb_not_ported("mode 5", a...); }
template <class... A> static void qsb_launch_kernel_subset(A... a) { qsb_not_ported("mode 6", a...); }
template <class... A> static void qsb_launch_kernel_subset_runs(A... a) { qsb_not_ported("mode 6", a...); }

#endif
