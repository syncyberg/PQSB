#!/bin/sh
# Builds the solver next to this script.
#   search      GPU build, if nvcc is on the PATH
#   search_cpu  CPU build of the same code, for testing
#   search_armsha_cpu  on 64-bit ARM only: the CPU build with the SHA-256 instructions (sha256_armv8.h)
#   search_metal       on Apple silicon: modes 4, 7 and 8 on the GPU through Metal (search.metal, metal_shim.h)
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
if [ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ]; then
    # The kernels, as one source with the headers it includes written in, built into search_metal: compiled when it
    # starts. Where Xcode is installed, xcrun metal and metallib also compile them ahead into search.metallib, which
    # search_metal loads from its own directory in place of the source.
    inline() { awk -v dir="$(dirname "$1")" 'function inc(f,  line) {
            while ((getline line < f) > 0) {
                if (line ~ /^#include "[^"]+"/) { split(line, p, "\""); inc(dir "/" p[2]) } else print line
            }
            close(f)
        } BEGIN { inc(ARGV[1]); exit }' "$1"; }
    { printf 'static const char QSB_METAL_SRC[] = R"QSBMETAL('; inline search.metal; printf ')QSBMETAL";\n'; } > search_metal_src.inc
    rm -f search.metallib
    if xcrun -f metal >/dev/null 2>&1 && xcrun -f metallib >/dev/null 2>&1; then
        xcrun metal -c -I . -o search.air search.metal && xcrun metallib -o search.metallib search.air && rm -f search.air
        echo "built search.metallib"
    else
        echo "xcrun metal not found (no Xcode): search_metal compiles its kernels when it starts"
    fi
    clang++ -O2 -std=gnu++17 -x c++ -c -o search_metal_host.o search_metal.cpp
    clang++ -O2 -std=gnu++17 -fobjc-arc -c -o metal_runtime.o metal_runtime.mm
    clang++ -o search_metal search_metal_host.o metal_runtime.o -framework Metal -framework Foundation
    rm -f search_metal_host.o metal_runtime.o
    echo "built search_metal"
fi
if command -v nvcc >/dev/null 2>&1; then
    nvcc -O3 -o search search.cu
    echo "built search"
else
    echo "nvcc not found: the GPU build was skipped"
fi
