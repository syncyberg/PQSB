# Our best P2WSH (SegWit v0) locks at four levels

The draft's Appendix C with the clamp on the last index removed, so 90 commitments fit with ten positions and 121
with nine, at 201 operations. Built by qsb2/p2wsh.py, in a development version of
this implementation not kept here. The scripts below were built with fresh secrets that were not kept: the commitments and the
ordinary key are placeholders, so their hashes and addresses mean nothing; the layout, every depth and every count
are exact. To make a real lock: `p2wsh.Lock.generate(D, N, clamp=False)`, or `python3 -m qsb2 p2wsh new LOCK.json
--pool 90` for the 2^80 one.

## The four versions

| level | positions | commitments | D at each position | script | signer's tries | forger, a try | RTX 5090, 3.62 billion a second | this CPU build, 1.1 million a second |
|---|---|---|---|---|---|---|---|---|
| easier, 2^72 | 10 | 90 | 3 x 58, 7 x 59 | 2,205 bytes, 201 ops | 2^29.89 | 2^-72.21 | 0.3 s | 15.0 min |
| 2^80, the draft's level | 10 | 90 | 4 x 58, 6 x 59 | 2,205 bytes, 201 ops | 2^37.89 | 2^-80.19 | 70.2 s | 3 days |
| 2^84.5 | 9 | 121 | 1 x 57, 3 x 58, 5 x 59 | 2,861 bytes, 201 ops | 2^41.22 | 2^-84.53 | 11.8 min | 27 days |
| 2^88 | 10 | 90 | 1 x 57, 3 x 58, 6 x 59 | 2,205 bytes, 201 ops | 2^45.89 | 2^-88.19 | 5.0 h | 684 days |

* The times are the expected tries at the measured rates [estimate], except where a run below says otherwise.
* Levels move in steps of 8 bits: each byte off one position's T multiplies both the signer's work and the forger's
  bound by 256. The order of the lengths does not change the signer's work, but the strict positions come first.
* The mix matters for the bound through Lemma 1's correction, whose first term is h x Delta at the first position:
  10 x 2^-90.2 = 2^-86.9 when it is at 58. So 5 x 58 then 5 x 59 has the signer's 2^45.89 but a bound of only
  2^-86.39; with 57 first, then 3 x 58 and 6 x 59, the bound is 2^-88.19.
* For comparison, the draft's own ten positions with 88 commitments and the clamp: 2,165 bytes, 2^38.23 at 2^-80.195,
  about 89 s; two mainnet spends, 104 s with the current solver. With the clamp, nine positions hold 119: 2^41.45.

## The best layout at every level, from a scan

Every number of positions from 4 to 12, each with the most commitments that fit in 201 operations without the clamp
(N = 2 (200 - 16 h) + h), and every mix of lengths from 55 to 59. Equal products tie; the table gives one each.

| forger at most | positions | commitments | signer's tries | RTX 5090 [estimate] |
|---|---|---|---|---|
| 2^-64 | 10 | 90 | 2^21.89 (bound 2^-64.21) | 0.0 s |
| 2^-68 | 9 | 121 | 2^25.22 (bound 2^-68.53) | 0.0 s |
| 2^-72 | 10 | 90 | 2^29.89 (bound 2^-72.21) | 0.3 s |
| 2^-76 | 9 | 121 | 2^33.22 (bound 2^-76.53) | 2.8 s |
| 2^-80 | 10 | 90 | 2^37.89 (bound 2^-80.19) | 70.2 s |
| 2^-84 | 9 | 121 | 2^41.22 (bound 2^-84.30) | 11.8 min |
| 2^-88 | 10 | 90 | 2^45.89 (bound 2^-88.19) | 5.0 h |
| 2^-92 | 9 | 121 | 2^49.22 (bound 2^-92.28) | 50.3 h |

Ten and nine positions alternate as the best: ten at 64, 72, 80, 88; nine at 68, 76, 84, 92.

## Why the last clamp can go

The draft bounds the last selection's index with `<n - h> OP_MIN`. Its own argument does not need it: an index is a
script number, never a 20-byte commitment, so each selection takes at most one commitment off the stack, and the drops
take a fixed number. If a selection took anything else, a commitment would be left on top after the drops, where the
first position takes its key B, and a 20-byte key fails. The freed operation pays for one more OP_2DROP: two more
commitments. The forger's bound does not depend on the number of commitments, as long as every selection rolls its
commitment out, so each opening serves once. Operations: ten positions, 10 x 5 + 40 + 10 x 11 + 1 = 201; nine
positions, 9 x 5 + 56 + 9 x 11 + 1 = 201. By tools/stack_search.py, 5 for a selection and 11 for a position, 4 of them
stack moves, are the fewest within its models.

## What was checked [run]

* Ten positions, 90 commitments, the same script for 2^72, 2^80 and 2^88 but for the lengths: a spend at test limits
  accepted by the model and Bitcoin Core's consensus library; of the values 0 to 199 for the last index only the honest
  one accepted; a forger's item planted under the witness, the HASH160 of each witness item in turn: no spend
  accepted; the CPU build of the solver found a spend with two positions at 58 bytes; on regtest, relayed under the
  default rules and mined.
* Nine positions, 121 commitments: two spends at test limits, every position at 59 bytes and the first at 58, accepted
  by the model and the consensus library; of the values 0 to 249 for the last index only the honest one accepted.
* The easier one at its real limits, 3 x 58 then 7 x 59: funded on regtest (Bitcoin Core 28.1), found by the CPU build
  of the solver in 305 s on 4 cores, accepted by the model and the consensus library, accepted by the mempool under
  the default relay rules, mined, and refused with one satoshi less. Its funding and spend are in
  segwit-72-real-spend.json.
* Not done: a spend at the real limits of the 2^80, 2^84.5 or 2^88 versions; a proof that the final-index argument
  holds for every witness of the exact unclamped script. The tests change one item of an honest witness at a time.

## The witness, bottom first

The ordinary signature; then for each position from the last down to the first: T, A, Sigma, B, its index, so the
first position's index is on top; then the witness script. 51 items and the script for ten positions, 46 for nine.
An index is the depth of the chosen commitment among those left, C_1 nearest the top. All stay standard: the script
under 3,600 bytes, at most 100 witness items, each at most 80 bytes.

## Listing: easier, 2^72, 10 positions, 90 commitments

2,205 bytes, 201 operations; D 3 x 58, 7 x 59; signer 2^29.886, forger 2^-72.209 a try.

# the 90 commitments C_j = HASH160(Sigma_j), C_1 on top
    0  <C ade96ea0..>             ops 0
   21  <C 4bd9b151..>             ops 0
       ... 87 more commitments ...
 1869  <C 6f2025a9..>             ops 0

# selection 1 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1890  <90>                       ops 0
 1892  OP_ROLL                    ops 1
 1893  OP_ROLL                    ops 2
 1894  <91>                       ops 2
 1896  OP_PICK                    ops 3
 1897  OP_HASH160                 ops 4
 1898  OP_EQUALVERIFY             ops 5

# selection 2 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1899  <93>                       ops 5
 1901  OP_ROLL                    ops 6
 1902  OP_ROLL                    ops 7
 1903  <94>                       ops 7
 1905  OP_PICK                    ops 8
 1906  OP_HASH160                 ops 9
 1907  OP_EQUALVERIFY             ops 10

# selection 3 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1908  <96>                       ops 10
 1910  OP_ROLL                    ops 11
 1911  OP_ROLL                    ops 12
 1912  <97>                       ops 12
 1914  OP_PICK                    ops 13
 1915  OP_HASH160                 ops 14
 1916  OP_EQUALVERIFY             ops 15

# selection 4 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1917  <99>                       ops 15
 1919  OP_ROLL                    ops 16
 1920  OP_ROLL                    ops 17
 1921  <100>                      ops 17
 1923  OP_PICK                    ops 18
 1924  OP_HASH160                 ops 19
 1925  OP_EQUALVERIFY             ops 20

# selection 5 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1926  <102>                      ops 20
 1928  OP_ROLL                    ops 21
 1929  OP_ROLL                    ops 22
 1930  <103>                      ops 22
 1932  OP_PICK                    ops 23
 1933  OP_HASH160                 ops 24
 1934  OP_EQUALVERIFY             ops 25

# selection 6 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1935  <105>                      ops 25
 1937  OP_ROLL                    ops 26
 1938  OP_ROLL                    ops 27
 1939  <106>                      ops 27
 1941  OP_PICK                    ops 28
 1942  OP_HASH160                 ops 29
 1943  OP_EQUALVERIFY             ops 30

# selection 7 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1944  <108>                      ops 30
 1946  OP_ROLL                    ops 31
 1947  OP_ROLL                    ops 32
 1948  <109>                      ops 32
 1950  OP_PICK                    ops 33
 1951  OP_HASH160                 ops 34
 1952  OP_EQUALVERIFY             ops 35

# selection 8 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1953  <111>                      ops 35
 1955  OP_ROLL                    ops 36
 1956  OP_ROLL                    ops 37
 1957  <112>                      ops 37
 1959  OP_PICK                    ops 38
 1960  OP_HASH160                 ops 39
 1961  OP_EQUALVERIFY             ops 40

# selection 9 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1962  <114>                      ops 40
 1964  OP_ROLL                    ops 41
 1965  OP_ROLL                    ops 42
 1966  <115>                      ops 42
 1968  OP_PICK                    ops 43
 1969  OP_HASH160                 ops 44
 1970  OP_EQUALVERIFY             ops 45

# selection 10 of 10: fetch its index, move the chosen commitment out, check the opening against it (the last: no clamp)
 1971  <117>                      ops 45
 1973  OP_ROLL                    ops 46
 1974  OP_ROLL                    ops 47
 1975  <118>                      ops 47
 1977  OP_PICK                    ops 48
 1978  OP_HASH160                 ops 49
 1979  OP_EQUALVERIFY             ops 50

# the commitments not chosen, dropped two at a time
 1980  OP_2DROP                   ops 51
 1981  OP_2DROP                   ops 52
       ... 37 more OP_2DROP ...
 2019  OP_2DROP                   ops 90

# position 0, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 0, then after the separator (Sigma, B) and (T, A) at digest 1
 2020  OP_OVER                    ops 91
 2021  <3>                        ops 91
 2022  OP_PICK                    ops 92
 2023  OP_CHECKSIGVERIFY          ops 93
 2024  <3>                        ops 93
 2025  OP_PICK                    ops 94
 2026  OP_SIZE                    ops 95
 2027  <58>                       ops 95
 2029  OP_EQUALVERIFY             ops 96
 2030  OP_OVER                    ops 97
 2031  OP_CHECKSIGVERIFY          ops 98
 2032  OP_CODESEPARATOR           ops 99
 2033  OP_CHECKSIGVERIFY          ops 100
 2034  OP_CHECKSIGVERIFY          ops 101

# position 1, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 1, then after the separator (Sigma, B) and (T, A) at digest 2
 2035  OP_OVER                    ops 102
 2036  <3>                        ops 102
 2037  OP_PICK                    ops 103
 2038  OP_CHECKSIGVERIFY          ops 104
 2039  <3>                        ops 104
 2040  OP_PICK                    ops 105
 2041  OP_SIZE                    ops 106
 2042  <58>                       ops 106
 2044  OP_EQUALVERIFY             ops 107
 2045  OP_OVER                    ops 108
 2046  OP_CHECKSIGVERIFY          ops 109
 2047  OP_CODESEPARATOR           ops 110
 2048  OP_CHECKSIGVERIFY          ops 111
 2049  OP_CHECKSIGVERIFY          ops 112

# position 2, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 2, then after the separator (Sigma, B) and (T, A) at digest 3
 2050  OP_OVER                    ops 113
 2051  <3>                        ops 113
 2052  OP_PICK                    ops 114
 2053  OP_CHECKSIGVERIFY          ops 115
 2054  <3>                        ops 115
 2055  OP_PICK                    ops 116
 2056  OP_SIZE                    ops 117
 2057  <58>                       ops 117
 2059  OP_EQUALVERIFY             ops 118
 2060  OP_OVER                    ops 119
 2061  OP_CHECKSIGVERIFY          ops 120
 2062  OP_CODESEPARATOR           ops 121
 2063  OP_CHECKSIGVERIFY          ops 122
 2064  OP_CHECKSIGVERIFY          ops 123

# position 3, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 3, then after the separator (Sigma, B) and (T, A) at digest 4
 2065  OP_OVER                    ops 124
 2066  <3>                        ops 124
 2067  OP_PICK                    ops 125
 2068  OP_CHECKSIGVERIFY          ops 126
 2069  <3>                        ops 126
 2070  OP_PICK                    ops 127
 2071  OP_SIZE                    ops 128
 2072  <59>                       ops 128
 2074  OP_EQUALVERIFY             ops 129
 2075  OP_OVER                    ops 130
 2076  OP_CHECKSIGVERIFY          ops 131
 2077  OP_CODESEPARATOR           ops 132
 2078  OP_CHECKSIGVERIFY          ops 133
 2079  OP_CHECKSIGVERIFY          ops 134

# position 4, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 4, then after the separator (Sigma, B) and (T, A) at digest 5
 2080  OP_OVER                    ops 135
 2081  <3>                        ops 135
 2082  OP_PICK                    ops 136
 2083  OP_CHECKSIGVERIFY          ops 137
 2084  <3>                        ops 137
 2085  OP_PICK                    ops 138
 2086  OP_SIZE                    ops 139
 2087  <59>                       ops 139
 2089  OP_EQUALVERIFY             ops 140
 2090  OP_OVER                    ops 141
 2091  OP_CHECKSIGVERIFY          ops 142
 2092  OP_CODESEPARATOR           ops 143
 2093  OP_CHECKSIGVERIFY          ops 144
 2094  OP_CHECKSIGVERIFY          ops 145

# position 5, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 5, then after the separator (Sigma, B) and (T, A) at digest 6
 2095  OP_OVER                    ops 146
 2096  <3>                        ops 146
 2097  OP_PICK                    ops 147
 2098  OP_CHECKSIGVERIFY          ops 148
 2099  <3>                        ops 148
 2100  OP_PICK                    ops 149
 2101  OP_SIZE                    ops 150
 2102  <59>                       ops 150
 2104  OP_EQUALVERIFY             ops 151
 2105  OP_OVER                    ops 152
 2106  OP_CHECKSIGVERIFY          ops 153
 2107  OP_CODESEPARATOR           ops 154
 2108  OP_CHECKSIGVERIFY          ops 155
 2109  OP_CHECKSIGVERIFY          ops 156

# position 6, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 6, then after the separator (Sigma, B) and (T, A) at digest 7
 2110  OP_OVER                    ops 157
 2111  <3>                        ops 157
 2112  OP_PICK                    ops 158
 2113  OP_CHECKSIGVERIFY          ops 159
 2114  <3>                        ops 159
 2115  OP_PICK                    ops 160
 2116  OP_SIZE                    ops 161
 2117  <59>                       ops 161
 2119  OP_EQUALVERIFY             ops 162
 2120  OP_OVER                    ops 163
 2121  OP_CHECKSIGVERIFY          ops 164
 2122  OP_CODESEPARATOR           ops 165
 2123  OP_CHECKSIGVERIFY          ops 166
 2124  OP_CHECKSIGVERIFY          ops 167

# position 7, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 7, then after the separator (Sigma, B) and (T, A) at digest 8
 2125  OP_OVER                    ops 168
 2126  <3>                        ops 168
 2127  OP_PICK                    ops 169
 2128  OP_CHECKSIGVERIFY          ops 170
 2129  <3>                        ops 170
 2130  OP_PICK                    ops 171
 2131  OP_SIZE                    ops 172
 2132  <59>                       ops 172
 2134  OP_EQUALVERIFY             ops 173
 2135  OP_OVER                    ops 174
 2136  OP_CHECKSIGVERIFY          ops 175
 2137  OP_CODESEPARATOR           ops 176
 2138  OP_CHECKSIGVERIFY          ops 177
 2139  OP_CHECKSIGVERIFY          ops 178

# position 8, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 8, then after the separator (Sigma, B) and (T, A) at digest 9
 2140  OP_OVER                    ops 179
 2141  <3>                        ops 179
 2142  OP_PICK                    ops 180
 2143  OP_CHECKSIGVERIFY          ops 181
 2144  <3>                        ops 181
 2145  OP_PICK                    ops 182
 2146  OP_SIZE                    ops 183
 2147  <59>                       ops 183
 2149  OP_EQUALVERIFY             ops 184
 2150  OP_OVER                    ops 185
 2151  OP_CHECKSIGVERIFY          ops 186
 2152  OP_CODESEPARATOR           ops 187
 2153  OP_CHECKSIGVERIFY          ops 188
 2154  OP_CHECKSIGVERIFY          ops 189

# position 9, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 9, then after the separator (Sigma, B) and (T, A) at digest 10
 2155  OP_OVER                    ops 190
 2156  <3>                        ops 190
 2157  OP_PICK                    ops 191
 2158  OP_CHECKSIGVERIFY          ops 192
 2159  <3>                        ops 192
 2160  OP_PICK                    ops 193
 2161  OP_SIZE                    ops 194
 2162  <59>                       ops 194
 2164  OP_EQUALVERIFY             ops 195
 2165  OP_OVER                    ops 196
 2166  OP_CHECKSIGVERIFY          ops 197
 2167  OP_CODESEPARATOR           ops 198
 2168  OP_CHECKSIGVERIFY          ops 199
 2169  OP_CHECKSIGVERIFY          ops 200

# the ordinary signature, under a key drawn for this lock
 2170  <key 023d7ca60f..>         ops 200
 2204  OP_CHECKSIG                ops 201

## Listing: 2^80, the draft's level, 10 positions, 90 commitments

2,205 bytes, 201 operations; D 4 x 58, 6 x 59; signer 2^37.886, forger 2^-80.195 a try.

# the 90 commitments C_j = HASH160(Sigma_j), C_1 on top
    0  <C 6a70b4b3..>             ops 0
   21  <C 3300d884..>             ops 0
       ... 87 more commitments ...
 1869  <C 5060a05d..>             ops 0

# selection 1 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1890  <90>                       ops 0
 1892  OP_ROLL                    ops 1
 1893  OP_ROLL                    ops 2
 1894  <91>                       ops 2
 1896  OP_PICK                    ops 3
 1897  OP_HASH160                 ops 4
 1898  OP_EQUALVERIFY             ops 5

# selection 2 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1899  <93>                       ops 5
 1901  OP_ROLL                    ops 6
 1902  OP_ROLL                    ops 7
 1903  <94>                       ops 7
 1905  OP_PICK                    ops 8
 1906  OP_HASH160                 ops 9
 1907  OP_EQUALVERIFY             ops 10

# selection 3 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1908  <96>                       ops 10
 1910  OP_ROLL                    ops 11
 1911  OP_ROLL                    ops 12
 1912  <97>                       ops 12
 1914  OP_PICK                    ops 13
 1915  OP_HASH160                 ops 14
 1916  OP_EQUALVERIFY             ops 15

# selection 4 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1917  <99>                       ops 15
 1919  OP_ROLL                    ops 16
 1920  OP_ROLL                    ops 17
 1921  <100>                      ops 17
 1923  OP_PICK                    ops 18
 1924  OP_HASH160                 ops 19
 1925  OP_EQUALVERIFY             ops 20

# selection 5 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1926  <102>                      ops 20
 1928  OP_ROLL                    ops 21
 1929  OP_ROLL                    ops 22
 1930  <103>                      ops 22
 1932  OP_PICK                    ops 23
 1933  OP_HASH160                 ops 24
 1934  OP_EQUALVERIFY             ops 25

# selection 6 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1935  <105>                      ops 25
 1937  OP_ROLL                    ops 26
 1938  OP_ROLL                    ops 27
 1939  <106>                      ops 27
 1941  OP_PICK                    ops 28
 1942  OP_HASH160                 ops 29
 1943  OP_EQUALVERIFY             ops 30

# selection 7 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1944  <108>                      ops 30
 1946  OP_ROLL                    ops 31
 1947  OP_ROLL                    ops 32
 1948  <109>                      ops 32
 1950  OP_PICK                    ops 33
 1951  OP_HASH160                 ops 34
 1952  OP_EQUALVERIFY             ops 35

# selection 8 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1953  <111>                      ops 35
 1955  OP_ROLL                    ops 36
 1956  OP_ROLL                    ops 37
 1957  <112>                      ops 37
 1959  OP_PICK                    ops 38
 1960  OP_HASH160                 ops 39
 1961  OP_EQUALVERIFY             ops 40

# selection 9 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1962  <114>                      ops 40
 1964  OP_ROLL                    ops 41
 1965  OP_ROLL                    ops 42
 1966  <115>                      ops 42
 1968  OP_PICK                    ops 43
 1969  OP_HASH160                 ops 44
 1970  OP_EQUALVERIFY             ops 45

# selection 10 of 10: fetch its index, move the chosen commitment out, check the opening against it (the last: no clamp)
 1971  <117>                      ops 45
 1973  OP_ROLL                    ops 46
 1974  OP_ROLL                    ops 47
 1975  <118>                      ops 47
 1977  OP_PICK                    ops 48
 1978  OP_HASH160                 ops 49
 1979  OP_EQUALVERIFY             ops 50

# the commitments not chosen, dropped two at a time
 1980  OP_2DROP                   ops 51
 1981  OP_2DROP                   ops 52
       ... 37 more OP_2DROP ...
 2019  OP_2DROP                   ops 90

# position 0, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 0, then after the separator (Sigma, B) and (T, A) at digest 1
 2020  OP_OVER                    ops 91
 2021  <3>                        ops 91
 2022  OP_PICK                    ops 92
 2023  OP_CHECKSIGVERIFY          ops 93
 2024  <3>                        ops 93
 2025  OP_PICK                    ops 94
 2026  OP_SIZE                    ops 95
 2027  <58>                       ops 95
 2029  OP_EQUALVERIFY             ops 96
 2030  OP_OVER                    ops 97
 2031  OP_CHECKSIGVERIFY          ops 98
 2032  OP_CODESEPARATOR           ops 99
 2033  OP_CHECKSIGVERIFY          ops 100
 2034  OP_CHECKSIGVERIFY          ops 101

# position 1, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 1, then after the separator (Sigma, B) and (T, A) at digest 2
 2035  OP_OVER                    ops 102
 2036  <3>                        ops 102
 2037  OP_PICK                    ops 103
 2038  OP_CHECKSIGVERIFY          ops 104
 2039  <3>                        ops 104
 2040  OP_PICK                    ops 105
 2041  OP_SIZE                    ops 106
 2042  <58>                       ops 106
 2044  OP_EQUALVERIFY             ops 107
 2045  OP_OVER                    ops 108
 2046  OP_CHECKSIGVERIFY          ops 109
 2047  OP_CODESEPARATOR           ops 110
 2048  OP_CHECKSIGVERIFY          ops 111
 2049  OP_CHECKSIGVERIFY          ops 112

# position 2, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 2, then after the separator (Sigma, B) and (T, A) at digest 3
 2050  OP_OVER                    ops 113
 2051  <3>                        ops 113
 2052  OP_PICK                    ops 114
 2053  OP_CHECKSIGVERIFY          ops 115
 2054  <3>                        ops 115
 2055  OP_PICK                    ops 116
 2056  OP_SIZE                    ops 117
 2057  <58>                       ops 117
 2059  OP_EQUALVERIFY             ops 118
 2060  OP_OVER                    ops 119
 2061  OP_CHECKSIGVERIFY          ops 120
 2062  OP_CODESEPARATOR           ops 121
 2063  OP_CHECKSIGVERIFY          ops 122
 2064  OP_CHECKSIGVERIFY          ops 123

# position 3, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 3, then after the separator (Sigma, B) and (T, A) at digest 4
 2065  OP_OVER                    ops 124
 2066  <3>                        ops 124
 2067  OP_PICK                    ops 125
 2068  OP_CHECKSIGVERIFY          ops 126
 2069  <3>                        ops 126
 2070  OP_PICK                    ops 127
 2071  OP_SIZE                    ops 128
 2072  <58>                       ops 128
 2074  OP_EQUALVERIFY             ops 129
 2075  OP_OVER                    ops 130
 2076  OP_CHECKSIGVERIFY          ops 131
 2077  OP_CODESEPARATOR           ops 132
 2078  OP_CHECKSIGVERIFY          ops 133
 2079  OP_CHECKSIGVERIFY          ops 134

# position 4, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 4, then after the separator (Sigma, B) and (T, A) at digest 5
 2080  OP_OVER                    ops 135
 2081  <3>                        ops 135
 2082  OP_PICK                    ops 136
 2083  OP_CHECKSIGVERIFY          ops 137
 2084  <3>                        ops 137
 2085  OP_PICK                    ops 138
 2086  OP_SIZE                    ops 139
 2087  <59>                       ops 139
 2089  OP_EQUALVERIFY             ops 140
 2090  OP_OVER                    ops 141
 2091  OP_CHECKSIGVERIFY          ops 142
 2092  OP_CODESEPARATOR           ops 143
 2093  OP_CHECKSIGVERIFY          ops 144
 2094  OP_CHECKSIGVERIFY          ops 145

# position 5, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 5, then after the separator (Sigma, B) and (T, A) at digest 6
 2095  OP_OVER                    ops 146
 2096  <3>                        ops 146
 2097  OP_PICK                    ops 147
 2098  OP_CHECKSIGVERIFY          ops 148
 2099  <3>                        ops 148
 2100  OP_PICK                    ops 149
 2101  OP_SIZE                    ops 150
 2102  <59>                       ops 150
 2104  OP_EQUALVERIFY             ops 151
 2105  OP_OVER                    ops 152
 2106  OP_CHECKSIGVERIFY          ops 153
 2107  OP_CODESEPARATOR           ops 154
 2108  OP_CHECKSIGVERIFY          ops 155
 2109  OP_CHECKSIGVERIFY          ops 156

# position 6, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 6, then after the separator (Sigma, B) and (T, A) at digest 7
 2110  OP_OVER                    ops 157
 2111  <3>                        ops 157
 2112  OP_PICK                    ops 158
 2113  OP_CHECKSIGVERIFY          ops 159
 2114  <3>                        ops 159
 2115  OP_PICK                    ops 160
 2116  OP_SIZE                    ops 161
 2117  <59>                       ops 161
 2119  OP_EQUALVERIFY             ops 162
 2120  OP_OVER                    ops 163
 2121  OP_CHECKSIGVERIFY          ops 164
 2122  OP_CODESEPARATOR           ops 165
 2123  OP_CHECKSIGVERIFY          ops 166
 2124  OP_CHECKSIGVERIFY          ops 167

# position 7, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 7, then after the separator (Sigma, B) and (T, A) at digest 8
 2125  OP_OVER                    ops 168
 2126  <3>                        ops 168
 2127  OP_PICK                    ops 169
 2128  OP_CHECKSIGVERIFY          ops 170
 2129  <3>                        ops 170
 2130  OP_PICK                    ops 171
 2131  OP_SIZE                    ops 172
 2132  <59>                       ops 172
 2134  OP_EQUALVERIFY             ops 173
 2135  OP_OVER                    ops 174
 2136  OP_CHECKSIGVERIFY          ops 175
 2137  OP_CODESEPARATOR           ops 176
 2138  OP_CHECKSIGVERIFY          ops 177
 2139  OP_CHECKSIGVERIFY          ops 178

# position 8, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 8, then after the separator (Sigma, B) and (T, A) at digest 9
 2140  OP_OVER                    ops 179
 2141  <3>                        ops 179
 2142  OP_PICK                    ops 180
 2143  OP_CHECKSIGVERIFY          ops 181
 2144  <3>                        ops 181
 2145  OP_PICK                    ops 182
 2146  OP_SIZE                    ops 183
 2147  <59>                       ops 183
 2149  OP_EQUALVERIFY             ops 184
 2150  OP_OVER                    ops 185
 2151  OP_CHECKSIGVERIFY          ops 186
 2152  OP_CODESEPARATOR           ops 187
 2153  OP_CHECKSIGVERIFY          ops 188
 2154  OP_CHECKSIGVERIFY          ops 189

# position 9, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 9, then after the separator (Sigma, B) and (T, A) at digest 10
 2155  OP_OVER                    ops 190
 2156  <3>                        ops 190
 2157  OP_PICK                    ops 191
 2158  OP_CHECKSIGVERIFY          ops 192
 2159  <3>                        ops 192
 2160  OP_PICK                    ops 193
 2161  OP_SIZE                    ops 194
 2162  <59>                       ops 194
 2164  OP_EQUALVERIFY             ops 195
 2165  OP_OVER                    ops 196
 2166  OP_CHECKSIGVERIFY          ops 197
 2167  OP_CODESEPARATOR           ops 198
 2168  OP_CHECKSIGVERIFY          ops 199
 2169  OP_CHECKSIGVERIFY          ops 200

# the ordinary signature, under a key drawn for this lock
 2170  <key 03926d6f0a..>         ops 200
 2204  OP_CHECKSIG                ops 201

## Listing: 2^84.5, 9 positions, 121 commitments

2,861 bytes, 201 operations; D 1 x 57, 3 x 58, 5 x 59; signer 2^41.221, forger 2^-84.530 a try.

# the 121 commitments C_j = HASH160(Sigma_j), C_1 on top
    0  <C 0e33a57e..>             ops 0
   21  <C 086ae7ae..>             ops 0
       ... 118 more commitments ...
 2520  <C 08a6c3c2..>             ops 0

# selection 1 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2541  <121>                      ops 0
 2543  OP_ROLL                    ops 1
 2544  OP_ROLL                    ops 2
 2545  <122>                      ops 2
 2547  OP_PICK                    ops 3
 2548  OP_HASH160                 ops 4
 2549  OP_EQUALVERIFY             ops 5

# selection 2 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2550  <124>                      ops 5
 2552  OP_ROLL                    ops 6
 2553  OP_ROLL                    ops 7
 2554  <125>                      ops 7
 2556  OP_PICK                    ops 8
 2557  OP_HASH160                 ops 9
 2558  OP_EQUALVERIFY             ops 10

# selection 3 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2559  <127>                      ops 10
 2561  OP_ROLL                    ops 11
 2562  OP_ROLL                    ops 12
 2563  <128>                      ops 12
 2566  OP_PICK                    ops 13
 2567  OP_HASH160                 ops 14
 2568  OP_EQUALVERIFY             ops 15

# selection 4 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2569  <130>                      ops 15
 2572  OP_ROLL                    ops 16
 2573  OP_ROLL                    ops 17
 2574  <131>                      ops 17
 2577  OP_PICK                    ops 18
 2578  OP_HASH160                 ops 19
 2579  OP_EQUALVERIFY             ops 20

# selection 5 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2580  <133>                      ops 20
 2583  OP_ROLL                    ops 21
 2584  OP_ROLL                    ops 22
 2585  <134>                      ops 22
 2588  OP_PICK                    ops 23
 2589  OP_HASH160                 ops 24
 2590  OP_EQUALVERIFY             ops 25

# selection 6 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2591  <136>                      ops 25
 2594  OP_ROLL                    ops 26
 2595  OP_ROLL                    ops 27
 2596  <137>                      ops 27
 2599  OP_PICK                    ops 28
 2600  OP_HASH160                 ops 29
 2601  OP_EQUALVERIFY             ops 30

# selection 7 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2602  <139>                      ops 30
 2605  OP_ROLL                    ops 31
 2606  OP_ROLL                    ops 32
 2607  <140>                      ops 32
 2610  OP_PICK                    ops 33
 2611  OP_HASH160                 ops 34
 2612  OP_EQUALVERIFY             ops 35

# selection 8 of 9: fetch its index, move the chosen commitment out, check the opening against it
 2613  <142>                      ops 35
 2616  OP_ROLL                    ops 36
 2617  OP_ROLL                    ops 37
 2618  <143>                      ops 37
 2621  OP_PICK                    ops 38
 2622  OP_HASH160                 ops 39
 2623  OP_EQUALVERIFY             ops 40

# selection 9 of 9: fetch its index, move the chosen commitment out, check the opening against it (the last: no clamp)
 2624  <145>                      ops 40
 2627  OP_ROLL                    ops 41
 2628  OP_ROLL                    ops 42
 2629  <146>                      ops 42
 2632  OP_PICK                    ops 43
 2633  OP_HASH160                 ops 44
 2634  OP_EQUALVERIFY             ops 45

# the commitments not chosen, dropped two at a time
 2635  OP_2DROP                   ops 46
 2636  OP_2DROP                   ops 47
       ... 53 more OP_2DROP ...
 2690  OP_2DROP                   ops 101

# position 0, T of exactly 57 bytes: (Sigma, A) and (T, B) at digest 0, then after the separator (Sigma, B) and (T, A) at digest 1
 2691  OP_OVER                    ops 102
 2692  <3>                        ops 102
 2693  OP_PICK                    ops 103
 2694  OP_CHECKSIGVERIFY          ops 104
 2695  <3>                        ops 104
 2696  OP_PICK                    ops 105
 2697  OP_SIZE                    ops 106
 2698  <57>                       ops 106
 2700  OP_EQUALVERIFY             ops 107
 2701  OP_OVER                    ops 108
 2702  OP_CHECKSIGVERIFY          ops 109
 2703  OP_CODESEPARATOR           ops 110
 2704  OP_CHECKSIGVERIFY          ops 111
 2705  OP_CHECKSIGVERIFY          ops 112

# position 1, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 1, then after the separator (Sigma, B) and (T, A) at digest 2
 2706  OP_OVER                    ops 113
 2707  <3>                        ops 113
 2708  OP_PICK                    ops 114
 2709  OP_CHECKSIGVERIFY          ops 115
 2710  <3>                        ops 115
 2711  OP_PICK                    ops 116
 2712  OP_SIZE                    ops 117
 2713  <58>                       ops 117
 2715  OP_EQUALVERIFY             ops 118
 2716  OP_OVER                    ops 119
 2717  OP_CHECKSIGVERIFY          ops 120
 2718  OP_CODESEPARATOR           ops 121
 2719  OP_CHECKSIGVERIFY          ops 122
 2720  OP_CHECKSIGVERIFY          ops 123

# position 2, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 2, then after the separator (Sigma, B) and (T, A) at digest 3
 2721  OP_OVER                    ops 124
 2722  <3>                        ops 124
 2723  OP_PICK                    ops 125
 2724  OP_CHECKSIGVERIFY          ops 126
 2725  <3>                        ops 126
 2726  OP_PICK                    ops 127
 2727  OP_SIZE                    ops 128
 2728  <58>                       ops 128
 2730  OP_EQUALVERIFY             ops 129
 2731  OP_OVER                    ops 130
 2732  OP_CHECKSIGVERIFY          ops 131
 2733  OP_CODESEPARATOR           ops 132
 2734  OP_CHECKSIGVERIFY          ops 133
 2735  OP_CHECKSIGVERIFY          ops 134

# position 3, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 3, then after the separator (Sigma, B) and (T, A) at digest 4
 2736  OP_OVER                    ops 135
 2737  <3>                        ops 135
 2738  OP_PICK                    ops 136
 2739  OP_CHECKSIGVERIFY          ops 137
 2740  <3>                        ops 137
 2741  OP_PICK                    ops 138
 2742  OP_SIZE                    ops 139
 2743  <58>                       ops 139
 2745  OP_EQUALVERIFY             ops 140
 2746  OP_OVER                    ops 141
 2747  OP_CHECKSIGVERIFY          ops 142
 2748  OP_CODESEPARATOR           ops 143
 2749  OP_CHECKSIGVERIFY          ops 144
 2750  OP_CHECKSIGVERIFY          ops 145

# position 4, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 4, then after the separator (Sigma, B) and (T, A) at digest 5
 2751  OP_OVER                    ops 146
 2752  <3>                        ops 146
 2753  OP_PICK                    ops 147
 2754  OP_CHECKSIGVERIFY          ops 148
 2755  <3>                        ops 148
 2756  OP_PICK                    ops 149
 2757  OP_SIZE                    ops 150
 2758  <59>                       ops 150
 2760  OP_EQUALVERIFY             ops 151
 2761  OP_OVER                    ops 152
 2762  OP_CHECKSIGVERIFY          ops 153
 2763  OP_CODESEPARATOR           ops 154
 2764  OP_CHECKSIGVERIFY          ops 155
 2765  OP_CHECKSIGVERIFY          ops 156

# position 5, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 5, then after the separator (Sigma, B) and (T, A) at digest 6
 2766  OP_OVER                    ops 157
 2767  <3>                        ops 157
 2768  OP_PICK                    ops 158
 2769  OP_CHECKSIGVERIFY          ops 159
 2770  <3>                        ops 159
 2771  OP_PICK                    ops 160
 2772  OP_SIZE                    ops 161
 2773  <59>                       ops 161
 2775  OP_EQUALVERIFY             ops 162
 2776  OP_OVER                    ops 163
 2777  OP_CHECKSIGVERIFY          ops 164
 2778  OP_CODESEPARATOR           ops 165
 2779  OP_CHECKSIGVERIFY          ops 166
 2780  OP_CHECKSIGVERIFY          ops 167

# position 6, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 6, then after the separator (Sigma, B) and (T, A) at digest 7
 2781  OP_OVER                    ops 168
 2782  <3>                        ops 168
 2783  OP_PICK                    ops 169
 2784  OP_CHECKSIGVERIFY          ops 170
 2785  <3>                        ops 170
 2786  OP_PICK                    ops 171
 2787  OP_SIZE                    ops 172
 2788  <59>                       ops 172
 2790  OP_EQUALVERIFY             ops 173
 2791  OP_OVER                    ops 174
 2792  OP_CHECKSIGVERIFY          ops 175
 2793  OP_CODESEPARATOR           ops 176
 2794  OP_CHECKSIGVERIFY          ops 177
 2795  OP_CHECKSIGVERIFY          ops 178

# position 7, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 7, then after the separator (Sigma, B) and (T, A) at digest 8
 2796  OP_OVER                    ops 179
 2797  <3>                        ops 179
 2798  OP_PICK                    ops 180
 2799  OP_CHECKSIGVERIFY          ops 181
 2800  <3>                        ops 181
 2801  OP_PICK                    ops 182
 2802  OP_SIZE                    ops 183
 2803  <59>                       ops 183
 2805  OP_EQUALVERIFY             ops 184
 2806  OP_OVER                    ops 185
 2807  OP_CHECKSIGVERIFY          ops 186
 2808  OP_CODESEPARATOR           ops 187
 2809  OP_CHECKSIGVERIFY          ops 188
 2810  OP_CHECKSIGVERIFY          ops 189

# position 8, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 8, then after the separator (Sigma, B) and (T, A) at digest 9
 2811  OP_OVER                    ops 190
 2812  <3>                        ops 190
 2813  OP_PICK                    ops 191
 2814  OP_CHECKSIGVERIFY          ops 192
 2815  <3>                        ops 192
 2816  OP_PICK                    ops 193
 2817  OP_SIZE                    ops 194
 2818  <59>                       ops 194
 2820  OP_EQUALVERIFY             ops 195
 2821  OP_OVER                    ops 196
 2822  OP_CHECKSIGVERIFY          ops 197
 2823  OP_CODESEPARATOR           ops 198
 2824  OP_CHECKSIGVERIFY          ops 199
 2825  OP_CHECKSIGVERIFY          ops 200

# the ordinary signature, under a key drawn for this lock
 2826  <key 03ae36c387..>         ops 200
 2860  OP_CHECKSIG                ops 201

## Listing: 2^88, 10 positions, 90 commitments

2,205 bytes, 201 operations; D 1 x 57, 3 x 58, 6 x 59; signer 2^45.886, forger 2^-88.194 a try.

# the 90 commitments C_j = HASH160(Sigma_j), C_1 on top
    0  <C 5933acda..>             ops 0
   21  <C 81b12bed..>             ops 0
       ... 87 more commitments ...
 1869  <C 46ec14d9..>             ops 0

# selection 1 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1890  <90>                       ops 0
 1892  OP_ROLL                    ops 1
 1893  OP_ROLL                    ops 2
 1894  <91>                       ops 2
 1896  OP_PICK                    ops 3
 1897  OP_HASH160                 ops 4
 1898  OP_EQUALVERIFY             ops 5

# selection 2 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1899  <93>                       ops 5
 1901  OP_ROLL                    ops 6
 1902  OP_ROLL                    ops 7
 1903  <94>                       ops 7
 1905  OP_PICK                    ops 8
 1906  OP_HASH160                 ops 9
 1907  OP_EQUALVERIFY             ops 10

# selection 3 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1908  <96>                       ops 10
 1910  OP_ROLL                    ops 11
 1911  OP_ROLL                    ops 12
 1912  <97>                       ops 12
 1914  OP_PICK                    ops 13
 1915  OP_HASH160                 ops 14
 1916  OP_EQUALVERIFY             ops 15

# selection 4 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1917  <99>                       ops 15
 1919  OP_ROLL                    ops 16
 1920  OP_ROLL                    ops 17
 1921  <100>                      ops 17
 1923  OP_PICK                    ops 18
 1924  OP_HASH160                 ops 19
 1925  OP_EQUALVERIFY             ops 20

# selection 5 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1926  <102>                      ops 20
 1928  OP_ROLL                    ops 21
 1929  OP_ROLL                    ops 22
 1930  <103>                      ops 22
 1932  OP_PICK                    ops 23
 1933  OP_HASH160                 ops 24
 1934  OP_EQUALVERIFY             ops 25

# selection 6 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1935  <105>                      ops 25
 1937  OP_ROLL                    ops 26
 1938  OP_ROLL                    ops 27
 1939  <106>                      ops 27
 1941  OP_PICK                    ops 28
 1942  OP_HASH160                 ops 29
 1943  OP_EQUALVERIFY             ops 30

# selection 7 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1944  <108>                      ops 30
 1946  OP_ROLL                    ops 31
 1947  OP_ROLL                    ops 32
 1948  <109>                      ops 32
 1950  OP_PICK                    ops 33
 1951  OP_HASH160                 ops 34
 1952  OP_EQUALVERIFY             ops 35

# selection 8 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1953  <111>                      ops 35
 1955  OP_ROLL                    ops 36
 1956  OP_ROLL                    ops 37
 1957  <112>                      ops 37
 1959  OP_PICK                    ops 38
 1960  OP_HASH160                 ops 39
 1961  OP_EQUALVERIFY             ops 40

# selection 9 of 10: fetch its index, move the chosen commitment out, check the opening against it
 1962  <114>                      ops 40
 1964  OP_ROLL                    ops 41
 1965  OP_ROLL                    ops 42
 1966  <115>                      ops 42
 1968  OP_PICK                    ops 43
 1969  OP_HASH160                 ops 44
 1970  OP_EQUALVERIFY             ops 45

# selection 10 of 10: fetch its index, move the chosen commitment out, check the opening against it (the last: no clamp)
 1971  <117>                      ops 45
 1973  OP_ROLL                    ops 46
 1974  OP_ROLL                    ops 47
 1975  <118>                      ops 47
 1977  OP_PICK                    ops 48
 1978  OP_HASH160                 ops 49
 1979  OP_EQUALVERIFY             ops 50

# the commitments not chosen, dropped two at a time
 1980  OP_2DROP                   ops 51
 1981  OP_2DROP                   ops 52
       ... 37 more OP_2DROP ...
 2019  OP_2DROP                   ops 90

# position 0, T of exactly 57 bytes: (Sigma, A) and (T, B) at digest 0, then after the separator (Sigma, B) and (T, A) at digest 1
 2020  OP_OVER                    ops 91
 2021  <3>                        ops 91
 2022  OP_PICK                    ops 92
 2023  OP_CHECKSIGVERIFY          ops 93
 2024  <3>                        ops 93
 2025  OP_PICK                    ops 94
 2026  OP_SIZE                    ops 95
 2027  <57>                       ops 95
 2029  OP_EQUALVERIFY             ops 96
 2030  OP_OVER                    ops 97
 2031  OP_CHECKSIGVERIFY          ops 98
 2032  OP_CODESEPARATOR           ops 99
 2033  OP_CHECKSIGVERIFY          ops 100
 2034  OP_CHECKSIGVERIFY          ops 101

# position 1, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 1, then after the separator (Sigma, B) and (T, A) at digest 2
 2035  OP_OVER                    ops 102
 2036  <3>                        ops 102
 2037  OP_PICK                    ops 103
 2038  OP_CHECKSIGVERIFY          ops 104
 2039  <3>                        ops 104
 2040  OP_PICK                    ops 105
 2041  OP_SIZE                    ops 106
 2042  <58>                       ops 106
 2044  OP_EQUALVERIFY             ops 107
 2045  OP_OVER                    ops 108
 2046  OP_CHECKSIGVERIFY          ops 109
 2047  OP_CODESEPARATOR           ops 110
 2048  OP_CHECKSIGVERIFY          ops 111
 2049  OP_CHECKSIGVERIFY          ops 112

# position 2, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 2, then after the separator (Sigma, B) and (T, A) at digest 3
 2050  OP_OVER                    ops 113
 2051  <3>                        ops 113
 2052  OP_PICK                    ops 114
 2053  OP_CHECKSIGVERIFY          ops 115
 2054  <3>                        ops 115
 2055  OP_PICK                    ops 116
 2056  OP_SIZE                    ops 117
 2057  <58>                       ops 117
 2059  OP_EQUALVERIFY             ops 118
 2060  OP_OVER                    ops 119
 2061  OP_CHECKSIGVERIFY          ops 120
 2062  OP_CODESEPARATOR           ops 121
 2063  OP_CHECKSIGVERIFY          ops 122
 2064  OP_CHECKSIGVERIFY          ops 123

# position 3, T of exactly 58 bytes: (Sigma, A) and (T, B) at digest 3, then after the separator (Sigma, B) and (T, A) at digest 4
 2065  OP_OVER                    ops 124
 2066  <3>                        ops 124
 2067  OP_PICK                    ops 125
 2068  OP_CHECKSIGVERIFY          ops 126
 2069  <3>                        ops 126
 2070  OP_PICK                    ops 127
 2071  OP_SIZE                    ops 128
 2072  <58>                       ops 128
 2074  OP_EQUALVERIFY             ops 129
 2075  OP_OVER                    ops 130
 2076  OP_CHECKSIGVERIFY          ops 131
 2077  OP_CODESEPARATOR           ops 132
 2078  OP_CHECKSIGVERIFY          ops 133
 2079  OP_CHECKSIGVERIFY          ops 134

# position 4, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 4, then after the separator (Sigma, B) and (T, A) at digest 5
 2080  OP_OVER                    ops 135
 2081  <3>                        ops 135
 2082  OP_PICK                    ops 136
 2083  OP_CHECKSIGVERIFY          ops 137
 2084  <3>                        ops 137
 2085  OP_PICK                    ops 138
 2086  OP_SIZE                    ops 139
 2087  <59>                       ops 139
 2089  OP_EQUALVERIFY             ops 140
 2090  OP_OVER                    ops 141
 2091  OP_CHECKSIGVERIFY          ops 142
 2092  OP_CODESEPARATOR           ops 143
 2093  OP_CHECKSIGVERIFY          ops 144
 2094  OP_CHECKSIGVERIFY          ops 145

# position 5, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 5, then after the separator (Sigma, B) and (T, A) at digest 6
 2095  OP_OVER                    ops 146
 2096  <3>                        ops 146
 2097  OP_PICK                    ops 147
 2098  OP_CHECKSIGVERIFY          ops 148
 2099  <3>                        ops 148
 2100  OP_PICK                    ops 149
 2101  OP_SIZE                    ops 150
 2102  <59>                       ops 150
 2104  OP_EQUALVERIFY             ops 151
 2105  OP_OVER                    ops 152
 2106  OP_CHECKSIGVERIFY          ops 153
 2107  OP_CODESEPARATOR           ops 154
 2108  OP_CHECKSIGVERIFY          ops 155
 2109  OP_CHECKSIGVERIFY          ops 156

# position 6, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 6, then after the separator (Sigma, B) and (T, A) at digest 7
 2110  OP_OVER                    ops 157
 2111  <3>                        ops 157
 2112  OP_PICK                    ops 158
 2113  OP_CHECKSIGVERIFY          ops 159
 2114  <3>                        ops 159
 2115  OP_PICK                    ops 160
 2116  OP_SIZE                    ops 161
 2117  <59>                       ops 161
 2119  OP_EQUALVERIFY             ops 162
 2120  OP_OVER                    ops 163
 2121  OP_CHECKSIGVERIFY          ops 164
 2122  OP_CODESEPARATOR           ops 165
 2123  OP_CHECKSIGVERIFY          ops 166
 2124  OP_CHECKSIGVERIFY          ops 167

# position 7, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 7, then after the separator (Sigma, B) and (T, A) at digest 8
 2125  OP_OVER                    ops 168
 2126  <3>                        ops 168
 2127  OP_PICK                    ops 169
 2128  OP_CHECKSIGVERIFY          ops 170
 2129  <3>                        ops 170
 2130  OP_PICK                    ops 171
 2131  OP_SIZE                    ops 172
 2132  <59>                       ops 172
 2134  OP_EQUALVERIFY             ops 173
 2135  OP_OVER                    ops 174
 2136  OP_CHECKSIGVERIFY          ops 175
 2137  OP_CODESEPARATOR           ops 176
 2138  OP_CHECKSIGVERIFY          ops 177
 2139  OP_CHECKSIGVERIFY          ops 178

# position 8, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 8, then after the separator (Sigma, B) and (T, A) at digest 9
 2140  OP_OVER                    ops 179
 2141  <3>                        ops 179
 2142  OP_PICK                    ops 180
 2143  OP_CHECKSIGVERIFY          ops 181
 2144  <3>                        ops 181
 2145  OP_PICK                    ops 182
 2146  OP_SIZE                    ops 183
 2147  <59>                       ops 183
 2149  OP_EQUALVERIFY             ops 184
 2150  OP_OVER                    ops 185
 2151  OP_CHECKSIGVERIFY          ops 186
 2152  OP_CODESEPARATOR           ops 187
 2153  OP_CHECKSIGVERIFY          ops 188
 2154  OP_CHECKSIGVERIFY          ops 189

# position 9, T of exactly 59 bytes: (Sigma, A) and (T, B) at digest 9, then after the separator (Sigma, B) and (T, A) at digest 10
 2155  OP_OVER                    ops 190
 2156  <3>                        ops 190
 2157  OP_PICK                    ops 191
 2158  OP_CHECKSIGVERIFY          ops 192
 2159  <3>                        ops 192
 2160  OP_PICK                    ops 193
 2161  OP_SIZE                    ops 194
 2162  <59>                       ops 194
 2164  OP_EQUALVERIFY             ops 195
 2165  OP_OVER                    ops 196
 2166  OP_CHECKSIGVERIFY          ops 197
 2167  OP_CODESEPARATOR           ops 198
 2168  OP_CHECKSIGVERIFY          ops 199
 2169  OP_CHECKSIGVERIFY          ops 200

# the ordinary signature, under a key drawn for this lock
 2170  <key 02fea61129..>         ops 200
 2204  OP_CHECKSIG                ops 201
