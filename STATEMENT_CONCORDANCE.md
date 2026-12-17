# Statement concordance for FAMILY-385 #10

[Paper](paper/main.pdf) · [Lean root](RealKFull.lean) · [Audit](verify/axioms.txt) · [Computed endpoints](verify/endpoints.txt) · [Exact transcript](verify/results.txt)

## Objects and assertions

Only \(D=37,41,44,57,73,76\) occur in `entries`. The table in the introduction identifies the other ten fields to explain the coverage of the series. No other paper's catalog, executable or Lean library enters this package.

A pair of integers denotes \(a+b\theta\) with \(\theta=(t+\sqrt D)/2\), \(t=D\bmod 2\), \(c=\lfloor D/4\rfloor\). The relation is \(\theta^2=t\theta+c\). The two real maxima of the absolute entries are \(M_1,M_2\). The height is \(M=\sqrt{M_1M_2}\). The paper works with triples of nonzero integral elements of sum zero generating the unit ideal in pairs. A canonical triple has \(\varepsilon^{-1}\le M_1/M_2<\varepsilon\), sorted coordinate pairs and the larger of the two sorted sign choices. Conjugation is a separate operation.

In Lean, `Z` is an integer pair and `Triple` consists of three such pairs. The list `orders` contains *all* positive ideal orders, with multiplicity, in term order and then in the order of `primeBases` for the displayed representatives. The mathematical identification of these lists is in Section 10.4. The predicate `full k orders` means that every element of the list is at least \(k\). The all-unit case has an empty list and is separately excluded. The tests `heightSquared` and `inside` calculate the product of the two maxima in ordered coordinates and compare it with \(2^{82}\).

| Claim | Scope | Basis |
|---|---|---|
| Theorem 1.1, finite part | Unconditional, \(M\le2^{41}, k\ge5\) | Section 10, exact join, independent anchor and hit checks, explicit catalog |
| No all-unit triple | Unconditional at all heights | Unit enumeration and two triangle inequalities in Sections 2 and 9 |
| Two-unit classification | Unconditional for \(j<j_*\), conditional on (S) at all heights from five | Section 9, signed trace sieve, then split-prime orders at 41 |
| Theorem 1.2 | Conditional on (S), all orders from five | Sections 3 through 8 and Appendix A, certified numerical comparisons |
| Theorem 1.1, all triples at arbitrary height | Conditional on (S) for \(k\ge6\) | Strict comparison with the search limit followed by order filtering |
| Remaining order-five question | Open even under (S) with at most one unit | \(2^{41}<M<\exp\mathcal H_D(5)\), with the exact upper comparisons recorded as fractions |

## Precise assembly boundary

The implication `RealKFull.classified` is formal bookkeeping over two explicit premises. Fix a row `x ∈ entries`, an order `k ≥ 6`, a triple `t`, a list `orders` and a proof of `full k orders`. Its two remaining arguments have the following types.

```lean
spectral : 1000*num x k < bits*ltwo*den k → inside x.D t
search : inside x.D t → full 5 orders → (t,orders) ∈ catalog x.D
```

The conclusion is `(t,orders) ∈ filtered x.D k`. The kernel proves the numerical antecedent by `coverage`, lowers the order by `lowerOrder`, applies the two supplied functions and proves membership of the filtered list. The type does not itself impose the ring-theoretic hypotheses, the canonical choice, the meaning of the order list or (S). In the application those facts justify supplying the two arguments. In particular `spectral` already contains the passage from a numerical inequality to this triple's height and `search` already contains the completeness assertion inside the window. Neither follows from the kernel calculations alone.

The corollary `classifiedRange` gives \(k\le8\), \(D\in\{41,57,76\}\), and at eight specifies the second row at 41 with orders \([8,8]\). For the converse direction the explicit rows exist, pass the arithmetic checks and have distinct order lists within each field. The finite counts at orders 5, 6, 7, 8 and 9 are respectively 5, 5, 4, 1 and 0, and `terminal` gives emptiness for every larger order.

## Kernel checks and mathematical interpretation

The development imports only Init and its own modules. [Audit.lean](Audit.lean) requests a report on every theorem. The replay compares the report byte for byte and checks names, duplicates and the allowed axiom set. Thirty of the 74 results are axiom-free. The only other dependencies allowed are `propext`, `Quot.sound` and `Classical.choice`. The reporting commands in [Report.lean](Report.lean) are separate from proofs.

| Paper | Kernel results | Interpretation and external steps |
|---|---|---|
| Section 2 | `productNorm`, `normStep`, `fundamental` | Polynomial identities and adjacent-square tests for both trace equations through \(b=356\). The integrality argument, the bound on \(b\) and the unit group argument are in the paper. |
| Norm division | `euclideanCover`, `squareTrap`, `fits_sound`, `cover_sound`, `euclidean` | Each leaf is checked on a closed square. Induction proves existence of a translating pair for arbitrary rational coordinates in the unit square with positive denominator. Section 2 applies this to quotients. The tree generator in [cover.py](verify/cover.py) is independently replaceable. The tests regenerate [Trees.lean](RealKFull/Trees.lean) and compare it exactly. |
| Lemmas 2.1 and 3.1 | `selection`, `selectionStep`, `leader`, `archSix`, `archTwelve` | Cross-products for the choice of a common term, the rational real estimates and two neighboring cubic tests in each of 32 cells. The product formula, cubic identity and concavity proof are in the text. |
| Proposition 4.1 | `tailBound`, `logTable`, `machin`, `gammaBound`, `fee`, `overweight` | Integer inequalities after series estimates and kernel integration. The spectral application and the rational overweight case are in the text. |
| Section 5 | `word121`, `word22`, `closeCosts` | Cleared inequalities for the pivot words. The coefficient rings, layers and local lifts are handled mathematically. |
| Section 6 | `gainRows`, `edgeLogs`, `edgeGains`, `increment`, `starts`, `propagate`, `debt_antitone` | The tests use twice the depths and weights in thousandths. The integral identity and superadditivity are derived in the paper. The extra margin column is bounded by rational Python integration and checked separately by quadrature. |
| Section 7 | `oddCosts`, `ternaryCosts`, `dyadicTwelve`, `dyadicSix` | Numerical local costs. The exceptional dyadic case occurs at 44 and 76, the larger ternary charge only at 57. Tame ramification at primes larger than 3 occurs at 37, 41, 11, 19, 73 and 19 in discriminant order. The paper derives contact depths and counts the marks. |
| Theorem 1.2, Section 8 | `table`, `row_valid`, `affine_ratio`, `tailForm`, `strict_tail`, `strict_step`, `den_pos`, `smallHeight` | The ratio of `num` to `den` is \(10^5\mathcal H_D(k)\). Cross-products check 24 cells and three transitions per field. The affine argument gives strict decrease throughout the tail. |
| Nonunit bound | `lastIncluded`, `finiteRecipTable`, `reciprocal`, `transport` | The least ideal norm is three at 37 and two elsewhere. The lower log grid gives an order test. Bisection finds \(N\), the kernel checks \(N,N+1\), and the computed \(C\) works for the entire finite list. |
| First covered order | `coverage`, `firstOrder` | The comparison at five exceeds 41 times the upper endpoint for \(\log 2\). All comparisons from six lie below 41 times the lower endpoint. Minimality is relative to equation (14) and this window. |
| Section 9 | `unitBoxes`, `unitLogTable`, `exponentLimits`, `unitSieve` | A finite all-unit check after the gap reduction. The ordered power tests and log brackets agree. The finite sieve returns exactly three signed candidates, all at 41. |
| Trace sieve | `traceStep`, `normStep`, `signedNorms`, `sieve_direct`, `candidates_direct` | Induction links the recurrence to direct evaluation of the same rejection predicate on powers, for every cutoff. |
| Residual tests | `consecutiveBounds`, `gapExcludes`, `exceptionalNorm`, `factorizations`, `splitExceptions` | The bisection witnesses exclude exponents 5 through 9. Justification of the trial procedure, including the coprime factor 45848063, is in Section 9. Exact division distinguishes orders 1 and 5 from orders 6 and 6. |
| Sections 10.1 to 10.3 | `binaryResidue`, `residueKey`, `pageCover`, `idealMinors` | Arithmetic for the residue field of size two, conjugate multiplication, page indices and mixed minors. The paper proves support coverage, the associate bounds, the hash lookup argument and the lattice index criterion. |
| Section 10.4 | `primeNorms`, `witnesses`, `conjugateClasses`, `catalogHeights`, `catalogProof` | Sums, Bézout identities, heights, conjugate permutations, exact prime divisions and unit remainders for the catalog. Section 10 identifies the prime ideals. |

## Other verification layers

[The join](verify/join.cpp) uses exact signed 64-bit coordinates and signed 128-bit intermediates. Unsigned hash wraparound is intentional. When two has a degree-one prime, the search enumerates disjoint supports at all primes of norm two or three. Otherwise it branches on the first small prime present. The C++ result is a computational part of the proof. [The verifier](verify/verify_zero_float.py) tests all 14,700,675 anchors for distinctness within their field, embedding range, coordinate content and independent Euler multiplicities by norm. It checks every primitive hit and compares the catalog with a direct signed join through \(2^{10}\). Regression tests include six joins at \(2^{22}\). The AST triple counts floating or complex literals, true divisions and direct calls to `float`, `complex`, `eval` or `exec` in the verifier Python sources.

[Endpoints.lean](RealKFull/Endpoints.lean) floors each series term at scale \(10^{13}\). The grid floor of the lower estimate is accepted only when the error bound fits strictly in the same \(10^{-8}\) cell. The upper endpoint is that floor plus one. For every unit both rational arguments from consecutive square-root indices must certify the same log floor. The program also derives the height, binary and unit cutoffs by adding one to floors of lower ratios, then verifies their brackets. The reciprocal constant uses the floor of \((N-1)\mathcal H_D(N)\) plus one. The [report](verify/endpoints.txt) records global constants, log cells, cubic indices, field rows and unit log cells. A field row starts with \(D,j_*,N,C\), then four groups of \(10^5h,b,\mathrm{num},\mathrm{den}\).

[The independent calculation](checks/check_independent_sympy.py) imports no verifier code. It reads the paper, endpoint report and transcript as data. It evaluates the fee by two methods, checks 18 integrals against symbolic formulas, checks the local budgets, recomputes directed bounds, factors the signed unit norms and verifies the catalog by exact algebraic expressions and lattice minors. The rational verifier encloses each gain margin in an interval of width \(10^{-16}\). The paper reports the interval indices, separating the 15 tuned and three coarser rows.

## External input and attribution

[The foundation fingerprints](verify/foundations.sha256) match #9 byte for byte. The SHA-256 of #9's source, used as the analytic and implementation reference, is `c11828a3d7efb30f4141c86aff9ffdb143c3b19bdcf95c780a6065435a6cc441`. This study reuses the general arguments and infrastructure with separate data, proofs and computations for the final six fields.

Appendix A gives the statements of Theorems 2.1 and 3.3 and Lemma 2.2 of the 14 December 2026 edition of [E], an unrefereed external preprint. The derivation of (S) identifies the weights, heights, masses, upper reflection sign, determinant inequality and continuity at real shifts. [The quotation checker](checks/check_quotations.py) verifies the digest offline. With a path to the pinned `build/main.tex` of [E] as an argument, it also verifies the whole source hash and compares the three bodies after resolving the original cross-references, adapting equation tags and applying italics across a paragraph break.
