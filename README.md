# A Unary Probabilistic Language with No Finite Syntactic Presentation

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25129027.svg)](https://doi.org/10.5281/zenodo.25129027)

**Yuanhongde Wang** · [Four-page note](paper/main.pdf) · [TeX](paper/main.tex) · [Main Lean theorem](lean/LawAnswer.lean) · [Result summary](RESULT.json)

**Answer: no.** A probabilistic finite automaton with three states computes

$$L(a^k)=(2^{-k}+4^{-k})/2,$$

yet its syntactic convex monoid has **no** presentation by finitely many generators and finitely many relations, even allowing arbitrary real probabilities in those relations.

The question appears in [Dagstuhl Seminar 25141, §3.17, p. 189](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue03/25141/DagRep.15.3.177/DagRep.15.3.177.pdf#page=13) and in [Lenke, Milius, Urbat and Wißmann, ICALP 2025, §3.5, p. 165:9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.165/LIPIcs.ICALP.2025.165.pdf#page=9). This is an answer about the **syntactic** object. The same language still has a finitely presented recognizer by their Theorems 3.18–3.19.

## Why the obstruction works

1. The syntactic image of a finite word distribution is the pair of moments of the random variable taking value `2⁻ᵏ` at length `k`. Two observations, with zero and one extra letter, recover both moments.
2. Zero variance detects a point mass and recovers its length. Thus a true unary equation has the same point mass on both sides or two nonsingleton supports.
3. Test a finite list of equations in a cyclic group of order `n` with an absorbing top. Every proper mixture of unequal points is top. For sufficiently large `n`, all equations on the list hold. But the chords joining lengths `0,n` and `1,n+1` meet in the moment plane; this true equation evaluates to two unequal residues in the test.
4. Substitution plus one return equation reduces an arbitrary finite set of generators to the chosen letter. No finite presentation escapes the test.

The test monoids are not cancellative. This is allowed in the full variety of convex monoids (ICALP §3.4). Cancellativity of syntactic monoids (Theorem 3.22) concerns the presented object, not the targets of the defining universal property. No claim here concerns presentations relative to a smaller class of targets.

## Proof map

All the declarations below are in `PFAExample`. The final declaration `answer` constructs a PFA, identifies its language, exhibits a syntactic object via finite probability laws and excludes finite presentations for every choice of that object.

| Source convention or argument | Lean files |
| --- | --- |
| PFA and acceptance probability: `PFA`, `computes` | [Reactive](lean/Reactive.lean) |
| All convex monoids, finite term presentations, generator transfer | [ConvexTerms](lean/ConvexTerms.lean) |
| Both-sided context readings and the moment kernel | [Moments](lean/Moments.lean) |
| Syntactic universal property on generators, explicit image | [Universal](lean/Universal.lean), [Hull](lean/Hull.lean) |
| Flat convex monoids, eventual modular agreement, rigidity | [Flat](lean/Flat.lean), [Approx](lean/Approx.lean), [Variance](lean/Variance.lean) |
| Crossing and finite-list obstruction for arbitrary generators | [Crossing](lean/Crossing.lean), [Obstruction](lean/Obstruction.lean) |
| Normalized finite weighted lists and extensional probability laws | [FiniteLaws](lean/FiniteLaws.lean), [LawMonoid](lean/LawMonoid.lean) |
| ICALP Definition 3.20 with factorization at every law, full result | [LawAnswer](lean/LawAnswer.lean) |

A unary word is a natural number; concatenation adds lengths. A finite law is an expectation functional on all real functions of length, represented by a finite list of nonnegative weights summing to one. This representation ignores repetitions, order and zero weights. Equality detects all point probabilities by testing indicator functions, and point probabilities determine every expectation by grouping a finite sum. The Lean development proves that every such functional is denoted by a term and conversely. Its convolution is independent addition of lengths. These are not completed hulls or infinite-support measures.

## Replay

Lean v4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; Python 3 with the standard library. From the project root with a compatible Lean toolchain manager:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The last script rebuilds all 13 local modules in a fresh temporary directory, treats warnings as errors, and checks 36 axiom reports. [Lean output](verification/lean-output.txt) · [Exact Python](verification/exact.py) · [Python output](verification/python-output.txt).

The separate script propagates the state distribution forward using rational arithmetic through length 520, checks the flat laws on small carriers at selected weights, compares 3,876 multisets of 15 word lengths in `0..4` (3,869 moment pairs), and verifies crossings and distinct residues for all moduli `2..512`. These are independent checks, not a substitute for the universal proof. The paper builds with Tectonic and Latin Modern fonts.

This research note, proof, code and exposition were developed with substantial AI assistance. Verification is not peer review or a guarantee of priority. [Citation](CITATION.cff) · [License](LICENSE).
