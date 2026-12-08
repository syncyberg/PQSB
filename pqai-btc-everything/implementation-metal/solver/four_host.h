/* four_host.h: the host side of modes 7 and 8 (four_job.h): reading a job, the tables derived from it, and the run
 * loop, which prints the records of search.cu (JOB, HIT, DONE). Written with the CUDA runtime calls and QSB_LAUNCH as
 * search.cu writes them, so that search.cu can include it after its own host code; today search_metal.cpp does, where
 * metal_shim.h answers those calls. Uses search.cu's rd, rd32, rd64, die, read_digest, block_kw, now_s, check, cmp_hit.
 */
#ifndef QSB_FOUR_HOST_H
#define QSB_FOUR_HOST_H

#include "four_job.h"

/* Mode 7: MAGIC, mode, the first sequence number (u32), the count (u64), T's bound and floor, the number of keys and
 * the keys (32 bytes each, ascending), then the digests z1 and z0 as read_digest reads them. */
static void load_four_nonce(const char *path, Job *job) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open the job file");
    memset(job, 0, sizeof *job);
    DevJob *d = &job->d;
    char magic[8];
    rd(f, magic, 8);
    if (memcmp(magic, "QSBJOB3", 8) != 0) die("not a job file of this version");
    d->mode = rd32(f);
    if (d->mode != MODE_FOUR_NONCE) die("four: not a job of mode 7");
    d->g_count = 1;
    d->g_start = rd32(f);
    job->gate_count = rd64(f);
    if (job->gate_count == 0 || (uint64_t)d->g_start + job->gate_count > 0x100000000ULL) die("four: bad range of sequence numbers");
    rd(f, d->g_bound[0], 32); rd(f, d->g_floor[0], 32);
    d->p_ntarg = rd32(f);
    if (d->p_ntarg < 2 || d->p_ntarg > 2 * POOL_MAX) die("four: bad number of keys");
    for (uint32_t t = 0; t < d->p_ntarg; t++) {
        rd(f, d->p_targ[t], 32);
        if (t && !le256(d->p_targ[t - 1], d->p_targ[t])) die("four: the keys are not in order");
    }
    read_digest(f, d, 0, 0);                     /* z1, the whole script */
    read_digest(f, d, 0, 1);                     /* z0, after the first separator */
    fclose(f);
}

/* Mode 8: MAGIC, mode, the first rank and the count (u64), z0, T's bound and floor, the keys, then cofs, q and the
 * script code, the number of positions and of picks, the offsets, the hash state and its message offset before each
 * push, and the shared end of the preimage. Every offset is checked against the others. */
static void load_four_subset(const char *path, FourSubJob *s, uint64_t *start, uint64_t *count) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open the job file");
    memset(s, 0, sizeof *s);
    char magic[8];
    rd(f, magic, 8);
    if (memcmp(magic, "QSBJOB3", 8) != 0) die("not a job file of this version");
    if (rd32(f) != MODE_FOUR_SUBSET) die("four: not a job of mode 8");
    *start = rd64(f); *count = rd64(f);
    rd(f, s->z0, 32); rd(f, s->bound, 32); rd(f, s->floor_, 32);
    s->n_targ = rd32(f);
    if (s->n_targ < 2 || s->n_targ > FOUR_TARG) die("four: bad number of keys");
    for (uint32_t t = 0; t < s->n_targ; t++) {
        rd(f, s->targ[t], 32);
        if (t && !le256(s->targ[t - 1], s->targ[t])) die("four: the keys are not in order");
    }
    s->cofs = rd32(f); s->q = rd32(f); s->base_len = rd32(f);
    if (s->base_len > FOUR_BASE_MAX) die("four: script code too long");
    rd(f, s->base, s->base_len);
    s->n_pos = rd32(f); s->picks = rd32(f);
    if (s->n_pos < 1 || s->n_pos > FOUR_ENTRIES || s->picks < 1 || s->picks > FOUR_PICKS || s->picks > s->n_pos)
        die("four: bad number of positions or picks");
    for (uint32_t k = 0; k < s->n_pos; k++) {
        s->pos[k] = rd32(f);
        if ((k && s->pos[k] < s->pos[k - 1] + FOUR_PUSH) || s->pos[k] + FOUR_PUSH > s->base_len) die("four: bad offset of a push");
    }
    for (uint32_t k = 0; k < s->n_pos; k++) {
        rd(f, s->mid[k], 32);
        s->mid_at[k] = rd32(f);
        if (s->mid_at[k] % 64 || s->mid_at[k] < s->cofs || s->mid_at[k] > s->cofs + s->pos[k]) die("four: bad hash state");
    }
    s->n_post = rd32(f);
    if (s->n_post % 16 || s->n_post > FOUR_POST_MAX) die("four: bad end of the preimage");
    uint32_t *post = (uint32_t *)calloc(FOUR_POST_MAX, 4);
    if (!post) die("out of memory");
    rd(f, post, 4 * (size_t)s->n_post);
    fclose(f);
    uint32_t P = s->picks;
    /* every deletion lies before q, and the gathered bytes stay inside the script code */
    if (s->q % 64 || s->q + P * FOUR_PUSH < s->cofs + s->pos[s->n_pos - 1] + FOUR_PUSH
        || s->q - s->cofs + P * FOUR_PUSH > s->base_len) die("four: bad start of the shared end");
    for (uint32_t m = 0; m <= s->n_pos; m++)
        for (uint32_t k = 0; k <= FOUR_PICKS; k++)
            s->binom[m][k] = k == 0 ? 1 : m == 0 ? 0 : s->binom[m - 1][k - 1] + s->binom[m - 1][k];
    for (uint32_t blk = 0; blk < s->n_post / 16; blk++) block_kw(post + 16 * blk, s->post_kw[blk]);
    free(post);
    for (int o = 0; o < 4; o++)                  /* the script code as big-endian words from every byte offset */
        for (uint32_t i = 0; i <= FOUR_BASE_MAX / 4; i++) {
            uint32_t v = 0;
            for (int b = 0; b < 4; b++) {
                uint32_t at = 4 * i + o + b;
                v = (v << 8) | (at < s->base_len ? s->base[at] : 0);
            }
            s->bw[o][i] = v;
        }
    if (s->q / 64 > FOUR_FULL_MAX) die("four: preimage too long");
    for (uint32_t blk = 0; blk < s->q / 64; blk++) {
        if (64 * blk < s->cofs) continue;        /* no deletion lies before such a block */
        uint32_t at = 64 * blk - s->cofs + P * FOUR_PUSH, m[16];
        for (int i = 0; i < 16; i++) m[i] = s->bw[at & 3][(at >> 2) + i];
        block_kw(m, s->full_kw[blk]);
    }
    if (*count == 0 || *start + *count > s->binom[s->n_pos][P]) die("four: bad range of ranks");
}

/* The run loop of modes 7 and 8: batches of `batch` tries (ranks or sequence numbers), hits sorted within a batch,
 * as search.cu's main and run_subset print them. */
static int run_four(const char **paths, int n_jobs, uint64_t from, uint64_t limit, int max_hits, uint32_t batch, uint32_t run) {
    uint32_t mode = peek_mode(paths[0]);
    Job *nh = NULL;
    FourSubJob *sh = NULL;
    uint64_t start = 0, count = 0;
    size_t size;
    if (mode == MODE_FOUR_NONCE) {
        nh = (Job *)calloc(1, sizeof(Job)); if (!nh) die("out of memory");
        load_four_nonce(paths[0], nh); count = nh->gate_count; size = sizeof(DevJob);
    } else {
        sh = (FourSubJob *)calloc(1, sizeof(FourSubJob)); if (!sh) die("out of memory");
        load_four_subset(paths[0], sh, &start, &count); size = sizeof(FourSubJob);
    }
    void *d_job;
    uint32_t *d_hit_cnt;
    uint64_t *d_hits;
    check(cudaMalloc(&d_job, size), "allocate");
    check(cudaMalloc((void **)&d_hit_cnt, 4), "allocate");
    check(cudaMalloc((void **)&d_hits, MAX_HITS * 16), "allocate");
    check(cudaMemcpy(d_job, nh ? (const void *)&nh->d : (const void *)sh, size, cudaMemcpyHostToDevice), "copy");
    uint64_t pos = from, searched = 0;
    int hits_out = 0, done = 0, job_i = 0;
    double t0 = now_s(), last = t0;
    if (pos >= count) die("the start is past the end of the search space");
    fprintf(stderr, "search, the legacy lock with four components, %s\n", nh ? "the nonce component" : "a subset component");
    if (n_jobs > 1) printf("JOB 0\n");
    while (!done) {
        uint64_t left = count - pos;
        uint32_t n = left < batch ? (uint32_t)left : batch;
        if (limit && searched + n > limit) n = (uint32_t)(limit - searched);
        uint32_t zero = 0;
        check(cudaMemcpy(d_hit_cnt, &zero, 4, cudaMemcpyHostToDevice), "copy");
        if (nh) QSB_LAUNCH(kernel_four_nonce, (n + 255) / 256, 256, (DevJob *)d_job, pos, n, d_hit_cnt, d_hits);
        else QSB_LAUNCH(kernel_four_subset, ((n + run - 1) / run + 127) / 128, 128, (FourSubJob *)d_job, start + pos, n, run,
                        sh->picks, d_hit_cnt, d_hits);
        check(cudaDeviceSynchronize(), "four kernel");
        check(cudaGetLastError(), "four kernel");
        searched += n;
        uint32_t n_hits;
        check(cudaMemcpy(&n_hits, d_hit_cnt, 4, cudaMemcpyDeviceToHost), "copy");
        if (n_hits > MAX_HITS) n_hits = MAX_HITS;
        if (n_hits) {
            uint64_t found[MAX_HITS * 2];
            check(cudaMemcpy(found, d_hits, (size_t)n_hits * 16, cudaMemcpyDeviceToHost), "copy");
            qsort(found, n_hits, 16, cmp_hit);
            for (uint32_t i = 0; i < n_hits && hits_out < max_hits; i++, hits_out++)
                if (nh) printf("HIT b=%u\n", nh->d.g_start + (uint32_t)found[2 * i]);
                else printf("HIT r=%llu\n", (unsigned long long)found[2 * i]);
            fflush(stdout);
        }
        pos += n;
        if (pos >= count) done = 1;
        if (hits_out >= max_hits || (limit && searched >= limit)) done = 1;
        else if (done && job_i + 1 < n_jobs) {   /* the next job, of the same mode */
            if (peek_mode(paths[job_i + 1]) != mode) die("several job files must be of one mode");
            ++job_i;
            if (nh) { load_four_nonce(paths[job_i], nh); count = nh->gate_count; }
            else load_four_subset(paths[job_i], sh, &start, &count);
            check(cudaMemcpy(d_job, nh ? (const void *)&nh->d : (const void *)sh, size, cudaMemcpyHostToDevice), "copy");
            pos = 0;
            printf("JOB %d\n", job_i);
            done = 0;
        }
        double t = now_s();
        if (t - last > 5 || done) {
            fprintf(stderr, "searched %.1f M at %.2f M/s\n", searched / 1e6, searched / 1e6 / (t - t0 + 1e-9));
            last = t;
        }
    }
    printf("DONE searched=%llu seconds=%.2f hits=%d\n", (unsigned long long)searched, now_s() - t0, hits_out);
    free(nh); free(sh);
    return 0;
}

#endif
