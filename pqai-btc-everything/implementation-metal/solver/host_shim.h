/* host_shim.h: lets search.cu compile and run on a CPU.
 *
 * The solver has one code path. With nvcc it runs on the GPU. With g++ and -DQSB_HOST_BUILD this header stands in
 * for CUDA: device memory is host memory, and a kernel launch is a loop over the same kernel function on a few
 * threads. The CPU build exists to test the solver, not to search with it.
 */
#ifndef QSB_HOST_SHIM_H
#define QSB_HOST_SHIM_H

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <thread>
#include <vector>

#define __device__
#define __global__
#define __constant__ static const
#define __forceinline__ inline
#define __noinline__ __attribute__((noinline))

static inline uint64_t __umul64hi(uint64_t a, uint64_t b) { return (uint64_t)(((unsigned __int128)a * b) >> 64); }

/* ---- the few CUDA runtime calls the solver makes */
typedef int cudaError_t;
enum { cudaSuccess = 0, cudaMemcpyHostToDevice = 1, cudaMemcpyDeviceToHost = 2, cudaLimitStackSize = 0 };
static inline cudaError_t cudaMalloc(void **p, size_t n) { *p = malloc(n ? n : 1); return *p ? cudaSuccess : 2; }
static inline cudaError_t cudaFree(void *p) { free(p); return cudaSuccess; }
static inline cudaError_t cudaMemcpy(void *dst, const void *src, size_t n, int) { memcpy(dst, src, n); return cudaSuccess; }
static inline cudaError_t cudaDeviceSynchronize() { return cudaSuccess; }
static inline cudaError_t cudaGetLastError() { return cudaSuccess; }
static inline cudaError_t cudaSetDevice(int) { return cudaSuccess; }
static inline cudaError_t cudaDeviceSetLimit(int, size_t) { return cudaSuccess; }
static inline const char *cudaGetErrorString(cudaError_t) { return "host build"; }
static inline uint32_t atomicAdd(uint32_t *p, uint32_t v) { return __sync_fetch_and_add(p, v); }

struct qsb_dim { unsigned x; };
static thread_local qsb_dim blockIdx, threadIdx, blockDim;
static int qsb_host_threads = 1;

template <class F> static void qsb_host_launch(unsigned grid, unsigned block, F body) {
    std::vector<std::thread> pool;
    for (int w = 0; w < qsb_host_threads; w++)
        pool.emplace_back([=]() {
            blockDim.x = block;
            for (unsigned b = (unsigned)w; b < grid; b += (unsigned)qsb_host_threads) {
                blockIdx.x = b;
                for (unsigned t = 0; t < block; t++) { threadIdx.x = t; body(); }
            }
        });
    for (auto &th : pool) th.join();
}
#define QSB_LAUNCH(kernel, grid, block, ...) qsb_host_launch(grid, block, [&]() { kernel(__VA_ARGS__); })

#endif
