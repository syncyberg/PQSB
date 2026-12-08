"""Expected time to sign, from the expected tries of each search and rates measured before. Estimates only.

RTX 5090, measured with the solver of solver/:
  P2WSH      3.6 billion tries a second over whole spends at level 80's lengths (3.94 to 4.16 billion over a fixed
             2^35 tries)
  scalars    no GPU search in this repository yet. A separate build of the same parts was measured on the same card:
             3.03 to 3.89 billion nonce tries a second with the lookup among the scalars, 374 and 614 million subset
             tries a second. Taken here: 3.8 billion, near the 3.79 billion of the solver's legacy mode 5, and 374 and 614 million

  four       the legacy lock with four components, the solver's modes 7 and 8 (GPU build of solver/search.cu, nvcc
             12.9), over fixed tries at level 124's sizes: 3.77 billion nonce tries a second, and 516, 505 and 502
             million subset tries a second for components 1, 2 and 3 (two rounds after a warm-up). At level 140's
             sizes: 4.30 billion, and 385, 471 and 437 million (t = 3, 4, 5; component 1 has only C(230, 3) subsets
             at a nonce, so each run of it is short). Taken here: level 124's rates for every level

MacBook Pro M3 (8 cores), loose: earlier runs of the same P2WSH search, built with the ARM SHA-256 instructions
(search_armsha_cpu) on all 8 cores, did 16 to 18 million tries a second; 17 million is taken here. The lock with
committed scalars runs in Python on that machine: one process here does about 370,000 nonce tries and 190,000 and
360,000 subset tries a second, and 8 cores of an M3 are taken as 5.5 times one, as for the C build. The lock with
four components: one process here does about 362,000 nonce tries and 245,000 subset tries a second. Expect a factor
of two either way.
"""
P2WSH_GPU, P2WSH_M3 = 3.6e9, 17e6
SCALARS_GPU = (3.8e9, 374e6, 614e6)
SCALARS_M3_PYTHON = (5.5 * 3.7e5, 5.5 * 1.9e5, 5.5 * 3.6e5)
FOUR_GPU = (3.77e9, 516e6, 505e6, 502e6)
FOUR_M3_PYTHON = (5.5 * 3.6e5, 5.5 * 2.45e5, 5.5 * 2.45e5, 5.5 * 2.45e5)


def p2wsh(lock):
    """(seconds on an RTX 5090, seconds on an M3)."""
    t = lock.owner_tries()
    return t / P2WSH_GPU, t / P2WSH_M3


def scalars(lock):
    """(seconds on an RTX 5090 with a GPU search like the separate build's, seconds on an M3 in Python)."""
    tries = lock.figures()['tries']
    return sum(x / r for x, r in zip(tries, SCALARS_GPU)), sum(x / r for x, r in zip(tries, SCALARS_M3_PYTHON))


def four(lock):
    """(seconds on an RTX 5090 with the solver at the rates measured at level 124, seconds on an M3 in Python) for the
    legacy lock with four components."""
    tries = lock.figures()['tries']
    return sum(x / r for x, r in zip(tries, FOUR_GPU)), sum(x / r for x, r in zip(tries, FOUR_M3_PYTHON))


def when(s):
    """A time, rounded for a table."""
    if s < 1: return 'under a second'
    if s < 120: return f'{s:.0f} s'
    if s < 7200: return f'{s / 60:.0f} min'
    if s < 3 * 86400: return f'{s / 3600:.1f} h'
    if s < 2 * 365 * 86400: return f'{s / 86400:.0f} days'
    return f'{s / 365 / 86400:.0f} years'
