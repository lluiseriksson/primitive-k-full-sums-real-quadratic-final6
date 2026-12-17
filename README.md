# Primitive k-full sums in the last six norm-Euclidean real quadratic rings

Paper, exact verification scripts, and standalone Lean 4.36.0 development for primitive signed sums of three nonzero algebraic integers of sum zero in the six real quadratic rings of fundamental discriminants

$$D \in \{37, 41, 44, 57, 73, 76\}, \qquad \mathcal{O}_D = \mathbb{Z}\!\left[\frac{t + \sqrt{D}}{2}\right],$$

corresponding to squarefree radicands $37, 41, 11, 57, 73, 19$. Together with the two companion studies [ARR-2026-1WV0KZE3TQ8E2907](https://airr.science/papers/ARR-2026-1WV0KZE3TQ8E2907/) ($D \in \{5, 8, 12, 13, 17\}$) and [ARR-2026-0CGM0HQA1S89FVGQ](https://airr.science/papers/ARR-2026-0CGM0HQA1S89FVGQ/) ($D \in \{21, 24, 28, 29, 33\}$), this completes coverage of all sixteen norm-Euclidean real quadratic fields.

* Manuscript: [paper/main.pdf](paper/main.pdf) ([LaTeX source](paper/main.tex))
* Statement concordance and verification boundary: [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md)

## Main results

A triple $(X_1, X_2, X_3)$ of nonzero algebraic integers in $\mathcal{O}_D$ with $X_1 + X_2 + X_3 = 0$ and $(X_i) + (X_j) = \mathcal{O}_D$ for $i \ne j$ is $k$-full if every positive prime ideal order $\operatorname{ord}_{\mathfrak{p}}(X_i)$ is at least $k$. We work modulo permutations and multiplication by a single common unit, without quotienting by Galois conjugation. The multiplicative height is $M = \sqrt{M_1 M_2}$ where $M_i = \max_j |\sigma_i(X_j)|$.

* **Unconditional finite classification ($M \le 2^{41}$, $k \ge 5$).** Exactly five classes occur at order five across the six rings: two in $D = 41$, two in $D = 57$, one in $D = 76$, and none in $D \in \{37, 44, 73\}$. All five persist at order six, four at order seven, and a unique class persists at order eight (from two conjugates of norm $-256$ summing to $1$ in $\mathbb{Q}(\sqrt{41})$). None occur for $k \ge 9$. Two of the five classes contain no unit entry, and every class is fixed by conjugation.
* **No all-unit triple (unconditional, all heights).** Triples with three unit entries are excluded unconditionally at every height in all six rings.
* **Conditional all-height classification.** Assuming hypothesis (S), derived line by line in Appendix A from Theorems 2.1 and 3.3 and Lemma 2.2 of the unrefereed external preprint [E], the height cap satisfies $M < 2^{41}$ for all $k \ge 6$ in all six rings. Consequently the classification holds at every height for $k \ge 6$, and also for $k = 5$ whenever at least two entries are units.
* **Open intervals at order five.** Even under (S), order-five triples with at most one unit entry remain open in the six explicit intervals $2^{41} < M < \exp(\mathcal{H}_D(5))$ (outer binary caps $2^{69}$ to $2^{77}$).

## Verification boundary

The separation between proof in the text, exact computation outside the kernel, and Lean 4 kernel checking is documented in Section 11 of [paper/main.pdf](paper/main.pdf) and in [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md).

* **Single conditional input.** All-height results for $k \ge 6$ and the two-unit case at $k = 5$ depend on hypothesis (S) from [E]. The finite classification through $M \le 2^{41}$ and the exclusion of all-unit triples are unconditional.
* **Lean 4.36.0 library (Init only, no Mathlib, no `grind`).** The Lean development proves the norm-Euclidean division certificates on rational points (including squares of side $1/8192$ at $D = 76$), exact rational arithmetic checks for the analytic constants, the eighteen calibration inequalities, the cap and order implications, the fundamental-unit boxes, the finite exponent sieve, ring arithmetic identities, and explicit catalog witnesses. All 74 audited theorems use at most the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (30 are axiom-free).
* **`classified` is formal bookkeeping over two explicit premises.** The premise `spectral` maps the certified numerical inequality below the search cutoff to the height predicate `inside` ($M^2 \le 2^{82}$). The premise `search` maps `inside` and order-five fullness to membership in the catalog. The Lean kernel proves neither premise, so `classified` alone establishes nothing without those mathematical and computational inputs.
* **Computer-assisted search outside the kernel.** The exhaustive search at $M \le 2^{41}$ is a C++20 join with signed 128-bit arithmetic scanning 61,685,074,940 pairs. Python independently validates coordinate content, embedding range, and norm multiplicities for all 14,700,675 anchors, checks all 8 primitive hits and 5 canonical classes, and repeats a direct signed join through $2^{10}$.
* **Independent recomputation.** `checks/check_independent_sympy.py` imports no verifier code. With SymPy and mpmath at 50-digit precision (and exact rationals) it recomputes the spectral fee, the eighteen calibration gains, all local budgets, the directed endpoints, the 24 cap cells, the unit sieve, and the catalog.
* **Mathematical arguments in the text.** The number field arguments, real and local analysis, derivation of (S), and completeness proofs for the enumeration and sieve appear in the paper.

## Layout

| Path | Contents |
| :- | :- |
| `RealKFull/`, `RealKFull.lean` | Lean 4.36.0 library (Init only, zero `grind`) |
| `Audit.lean`, `verify/axioms.txt` | Axiom report for all 74 theorems and expected output |
| `Report.lean`, `verify/endpoints.txt` | Computed integer endpoints and expected output |
| `verify/verify_zero_float.py` | Exact integer verifier and driver for the C++20 joins |
| `verify/arithmetic.py`, `verify/bounds.py`, `verify/cover.py` | Exact quadratic arithmetic, unit sieve, comparison caps, and division covers |
| `verify/join.cpp` | Signed 128-bit pair join |
| `verify/test_verify.py` | pytest suite (69 tests) |
| `verify/results.txt` | Expected output of the full replay at $2^{41}$ |
| `verify/foundations.sha256` | SHA-256 fingerprints of the source texts of [E], [B], [R], [K], [Q] |
| `verify/replay.sh` | Full offline replay, including byte-identical PDF rebuild |
| `checks/check_independent_sympy.py` | Independent SymPy and mpmath recomputation |
| `checks/check_quotations.py` | Digest check of the Appendix A quotations of [E] |
| `checks/ci_fast_replay.py` | Fast replay used by continuous integration |
| `paper/` | LaTeX source and compiled PDF |

## Reproduce

Requirements: Lean 4.36.0 via `elan` (pinned in `lean-toolchain`), Python 3.12 with `pytest`, `sympy`, and `mpmath`, and GNU C++20 (`g++`) with `__int128` support.

```sh
sha256sum --strict --check SHA256SUMS
lake build --wfail
lake env lean Audit.lean | diff -u verify/axioms.txt -
lake env lean Report.lean | diff -u verify/endpoints.txt -
pytest -W error -p no:cacheprovider -q verify
python3 -W error verify/verify_zero_float.py | diff -u verify/results.txt -
python3 -W error checks/check_independent_sympy.py
```

The full join at $2^{41}$ takes several minutes on multiple cores. Set `JOIN_WORKERS=1` to reduce peak memory. Running `bash verify/replay.sh` executes the full pipeline in a clean temporary directory and rebuilds the PDF with three pdfLaTeX passes (byte-identical PDF output requires TeX Live 2023).

## Continuous integration

On every push and tag, GitHub Actions verifies `SHA256SUMS`, builds the Lean library with `lake build --wfail`, checks forbidden tokens (including `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial`, `csimp`, `grind`, and `Mathlib`), diffs the axiom audit and endpoint report against `verify/axioms.txt` and `verify/endpoints.txt`, and confirms that all 74 theorems use only standard axioms. It then runs the zero-float AST audit, compiles `verify/join.cpp` with `-Wall -Wextra -Werror -ftrapv`, executes the 69 pytest tests, verifies the Appendix A quotation digest, runs `checks/ci_fast_replay.py` (reproducing `verify/results.txt`, verifying all 2^41 Euler columns, and running the real C++20 join for all six fields at $2^{34}$ with full anchor validation), and executes `checks/check_independent_sympy.py`.

## References

* [E] OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, Theorems 2.1 and 3.3 and Lemma 2.2.
* [B] OpenAI, *Beal's conjecture and primes of order three*, preprint, 14 December 2026.
* [F] L. Eriksson, *Primitive k-full sums in five real quadratic Euclidean rings*, AIRR.SCIENCE `ARR-2026-1WV0KZE3TQ8E2907`.
* [G] L. Eriksson, *Primitive k-full sums in five further real quadratic Euclidean rings*, AIRR.SCIENCE `ARR-2026-0CGM0HQA1S89FVGQ`.
* [L] F. Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Section 4.

## License

Code, Lean sources, and verification scripts are released under the [MIT License](LICENSE). Copyright (c) 2026 Lluis Eriksson.
