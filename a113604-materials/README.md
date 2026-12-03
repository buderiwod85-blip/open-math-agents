# Prime hits in the decimal digit-sum iteration (OEIS A113604)

For a positive integer $n$, let $s(n)$ be its decimal digit sum and put $f(n)=n+s(n)$. Every orbit starting at $1\le n\le 10^{1000}$ with $3\nmid n$ passes through the prime $10^{1000}+121009$. The starting value counts as the zeroth iterate. Murthy's conjecture that every such orbit eventually hits a prime for unrestricted $n$ remains open. [OEIS A113604](https://oeis.org/A113604) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a113604)

## Why 6,001 entries cover all the starting values

Write $B=10^{1000}$. Positive orbits strictly increase because their digit sums are positive. Also $f(x)\equiv 2x\pmod 3$, so an orbit starting outside the multiples of three stays outside them.

At its first visit to $[B,\infty)$ the orbit is at $B+a$. A preceding term below $B$ has at most 1,000 digits and advances by at most 9,000. A start at $B$ gives $a=0$ immediately. Thus $0\le a\le 9000$ suffices in all cases. Removing offsets with $3\mid (a+1)$ leaves 6,001 possible entries.

For $0\le a\le121009$, the digit sum of $B+a$ equals $1+s(a)$. On these offsets one step therefore takes $a$ to $a+1+s(a)$. Mark 121009, then visit smaller offsets in descending order and mark each one whose successor already has a mark. A marked offset reaches the target because its successor strictly exceeds it. All 6,001 entry offsets receive marks. The longest path from one of these entries takes 5,603 steps to the common target. An orbit can pass through other primes earlier.

## Reproduce the checks

From this directory run the following command with Python 3.8 or later. It uses the standard library.

```sh
python -B check_orbits.py
```

The program verifies the 117-row ECPP certificate for $10^{1000}+121009$, checks the 6,001 offsets by descending induction, and replays the orbits on the full integers. The forward replay checks 11,376 distinct transitions. PARI/GP 2.17.3 generated the certificate. To check it independently in GP, run the following two lines from this directory. The result is 1. [PARI certificate format](https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html#primecert)

```gp
C = read("prime-1000.json");
(C[1][1] == 10^1000 + 121009) && primecertisvalid(C)
```

**Lean proof through $10^{28}$.** In `Bounded.lean`, theorem `A113604.bounded_prime_hit` proves that every positive starting value at most $10^{28}$ and coprime to three reaches a prime. The proof follows those orbits to $10^{28}+100911$ and verifies that number using a Lucas certificate. Run the following command from a configured [formal-conjectures checkout at commit 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib dependencies. The file prints `propext`, `Classical.choice` and `Quot.sound` as the theorem's axioms.

```sh
lake env lean /path/to/Bounded.lean
```

**First prime through $10^9$.** The C++17 verifier computes the first prime reached from each of the 666,666,667 eligible starting values in this interval. The unique slowest start is 341,220,242. Its first prime is 341,226,751 after 229 steps. The verifier checks the small range through 100,000 by direct iteration and trial division. See `verification.json` for the counts and `record-orbit.json` for factors of the 229 preceding composite terms.

```sh
g++ -O3 -std=c++17 verify.cpp -o verify
./verify
```

## Sources

The finite proofs and accompanying checks were prepared for GitHub contributor [buderiwod85-blip](https://github.com/buderiwod85-blip) using Codex.

Amarnath Murthy proposed the conjecture in 2005. The orbit argument uses the behavior near powers of ten studied by Willie Wong and Max Alekseyev. [OEIS A113604](https://oeis.org/A113604) · [Convergence of rivers of numbers](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers)

The Lean source credits OriRune for digit-sum lemmas, kzwrx for the modular exponentiation and Lucas verifier, and Vaed Prasad for earlier numerical certificate work cited by that verifier. The respective upstream sources are identified in the file header. [Digit-sum lemmas](https://github.com/lefttosolve2/open-math-agents/blob/f0cdf56f51673b30b660016558836c1248d8da68/reductions/oeis-a230299.R1.lean) · [Lucas verifier](https://github.com/lefttosolve2/open-math-agents/blob/f0cdf56f51673b30b660016558836c1248d8da68/proofs/arxiv-1804.07104.R1.H2.lean#L2007-L2054) · [Earlier certificate contribution](https://github.com/lefttosolve2/open-math-agents/pull/6801)
