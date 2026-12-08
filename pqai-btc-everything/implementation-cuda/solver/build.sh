#!/bin/sh
# Builds the solver next to this script.
#   search      GPU build, if nvcc is on the PATH
#   search_cpu  CPU build of the same code, for testing
#   search_armsha_cpu  on 64-bit ARM only: the CPU build with the SHA-256 instructions (sha256_armv8.h)
set -e
cd "$(dirname "$0")"
g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -pthread -o search_cpu search.cu
echo "built search_cpu"
case "$(uname -m)" in
    arm64|aarch64)
        g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_ARM_SHA -pthread -o search_armsha_cpu search.cu
        echo "built search_armsha_cpu"
        ;;
esac
if command -v nvcc >/dev/null 2>&1; then
    nvcc -O3 -o search search.cu
    echo "built search"
else
    echo "nvcc not found: the GPU build was skipped"
fi
