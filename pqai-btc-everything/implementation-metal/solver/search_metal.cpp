/* search_metal.cpp: the solver for an Apple GPU, through Metal. The same arguments, job files and records as search.cu.
 * search.cu's host code is compiled as for the CPU build and metal_shim.h sends its launches to search.metal; modes 7
 * and 8 (the legacy lock with four components) run through four_host.h, every other mode through search.cu's main.
 * Built by build.sh on Apple silicon. */
#define QSB_HOST_BUILD
#include "metal_shim.h"
#define main qsb_search_main
#include "search.cu"
#undef main
#include "four_host.h"

int main(int argc, char **argv) {
    const char *paths[MAX_JOB_FILES];
    int n_jobs = 0;
    uint64_t from = 0, limit = 0;
    int max_hits = 1;
    uint32_t batch = 1 << 20, run = SUB_RUN;
    for (int i = 1; i < argc; i++) {           /* search.cu's arguments; --device and --threads mean nothing here */
        const char *a = argv[i];
        const char *v = i + 1 < argc ? argv[i + 1] : NULL;
        if (!strcmp(a, "--from") && v) { from = strtoull(v, 0, 0); i++; }
        else if (!strcmp(a, "--limit") && v) { limit = strtoull(v, 0, 0); i++; }
        else if (!strcmp(a, "--max-hits") && v) { max_hits = atoi(v); i++; }
        else if ((!strcmp(a, "--device") || !strcmp(a, "--threads")) && v) i++;
        else if (!strcmp(a, "--batch") && v) { batch = (uint32_t)strtoul(v, 0, 0); i++; }
        else if (!strcmp(a, "--run") && v) { run = (uint32_t)strtoul(v, 0, 0); i++; }
        else if (a[0] != '-' && n_jobs < MAX_JOB_FILES) paths[n_jobs++] = a;
        else die("usage: search_metal JOB [JOB ...] [--from N] [--limit N] [--max-hits N] [--batch N] [--run N]");
    }
    if (!n_jobs) die("no job file");
    uint32_t mode = peek_mode(paths[0]);
    if (mode != MODE_FOUR_NONCE && mode != MODE_FOUR_SUBSET) return qsb_search_main(argc, argv);
    if (batch == 0 || run == 0 || max_hits < 1) die("bad --batch, --run or --max-hits");
    return run_four(paths, n_jobs, from, limit, max_hits, batch, run);
}
