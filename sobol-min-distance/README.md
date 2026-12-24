# Minimum distance of the 2D Sobol' sequence for every number of points: proof of Suzuki's conjecture

## What is proved

The Sobol' sequence is a standard low-discrepancy sequence for quasi-Monte Carlo integration. How close do its points come to each other? For the first N points of the two-dimensional Sobol' sequence, Kosuke Suzuki ([J. Approx. Theory 321–322 (2027), 106356](https://doi.org/10.1016/j.jat.2026.106356), [arXiv 2508.14803](https://arxiv.org/abs/2508.14803)) computed the separation radius, which is half of the minimum distance, when N = 2^m is a power of two. For general N, Suzuki listed four families of close pairs (x_p, x_q) and conjectured that, for q ≥ 4, a pair updates the minimum distance if and only if it belongs to these families.

This folder contains a proof of Suzuki's conjecture, checked by the proof assistant Lean 4. "Updates" means that the point x_q strictly lowers the minimum distance and that (x_p, x_q) has the new minimum distance. As a result, the exact minimum distance of the first N points is known for every N ≥ 2, as an explicit step function. The minimum distance d(N) satisfies 1/(2N) < d(N) < 2^(1/4) · N^(-3/4) for every N ≥ 2. Equivalently, the separation radius ρ(N) = d(N)/2 satisfies 1/(4N) < ρ(N) < 2^(-3/4) · N^(-3/4), and both constants are best possible: limsup N^(3/4) ρ(N) = 2^(-3/4) and liminf N ρ(N) = 1/4. The number D(N) of strict decreases among d(2), d(3), …, d(N) is ½ (log₂ log₂ N)² + O(log₂ log₂ N).

Distances are in the maximum norm (ℓ^∞), without wrap-around. The points are in radical-inverse order, starting with index 0, and **not** in Gray-code order.

Author: Tianyu Huang, MIT CSAIL, tianyuh@mit.edu. The paper with the full proof is [paper.pdf](paper.pdf).

## Responsibility

The author, Tianyu Huang, has checked the results in this folder and takes full responsibility for them. The proofs and the text were developed with assistance from Claude (Anthropic).

## What was already proved, and what is new here

"Found" refers to searches of the web, arXiv, Zenodo and GitHub repositories on 23 December 2026. Theorem numbers of papers with an arXiv link are those of the arXiv version.

| Theorem | Proved before? | Machine-checked before? | What is new here |
|---|---|---|---|
| Theorem 1.1, Suzuki's conjecture: for q ≥ 4 the minimum distance drops exactly at the four families | No proof found. The conjecture, the four families and their distances are Suzuki's (arXiv 2508.14803v2, Section 4 and Theorem 4.1, 2025). Checked numerically there for q ≤ 2^15 | None found | The proof, for all q ≥ 4 |
| Theorem 1.2, exact minimum distance for every N ≥ 2 | For N = 2^m: Suzuki, Theorem 1.1. Before that, Goda, Proc. AMS 152 (2024), [arXiv 2311.05830](https://arxiv.org/abs/2311.05830), Theorem 2.2, had the exact Euclidean value for N = 2^m - 1 with m = 2^w - 1, w > 1, and Dick, Goda, Suzuki, Math. Comp. (2026), [doi:10.1090/mcom/4263](https://doi.org/10.1090/mcom/4263), [arXiv 2501.18226](https://arxiv.org/abs/2501.18226), Theorem 4.2, the upper bound ρ(N) ≤ 1/N for N = 2^(2^v). As d(N) does not increase with N, Suzuki's values also give d(N) between two consecutive powers of two with the same value, for example d(N) = 1/16 for 16 ≤ N ≤ 32. No formula for every N was found | None found | The values for all N |
| Theorem 1.3, 1/(4N) < ρ(N) < 2^(-3/4) N^(-3/4) for N ≥ 2, with sharp constants | Suzuki, Corollary 1.3: ρ(N) ≤ 2^(-3/4) N^(-3/4) for N ≥ 64, and with constant 2^(-1/2) for N ≥ 2. A lower bound of order 1/N: Sobol' and Shukhman (2007), as reported by Goda (2024) | None found | The constant 2^(-3/4) for all N ≥ 2 with strict inequality, and both limits. The lower bound 1/(4N) is elementary, new is that its constant is best possible |
| Corollary 1.4, the number of drops up to N is ½ (log₂ log₂ N)² + O(log₂ log₂ N) | No earlier statement known to us. It is a direct count in Table 1 | None found | The count |
| Related, not proved here: no Sobol' sequence is quasi-uniform, in any dimension s ≥ 2 | s = 2: Goda (2024), Theorem 2.2. All s ≥ 2: Leonhard Grünschloß (Gruenschloss), *Low-discrepancy quasi-uniform digital sequences in every dimension*, Corollary 13, 30 October 2026, preprint, not refereed, [doi:10.5281/zenodo.23769768](https://doi.org/10.5281/zenodo.23769768) | The author's archive contains a Lean formalisation | Nothing. For s = 2 that corollary gives close pairs along a sparse sequence of N, but no value of d(N) and no statement on Suzuki's pairs |

The proof uses the same basic tools as Suzuki's proof for N = 2^m: the block form of Pascal's matrix modulo 2 and the digits of two close numbers. It adds a reduction to the high digits, where only four vectors are possible, and a list of ranges that covers all N.

## The exact values

Here V = 2^v and W = 2^w. The separation radius is half of the minimum distance.

| Range | N from | N to | Minimum distance | Parameters |
|---|---|---|---|---|
| | 2 | 2 | 1/2 | |
| | 3 | 4 | 1/4 | |
| (a) | 2^(V-1) + 2 | 2^(V+1) + 4 | 2^(-V) | v ≥ 2 |
| (b) | 2^(V+1) + 5 | 2^(V+2) - 2^V | 3 · 2^(-V-2) | v ≥ 2 |
| (c) | 2^(V+W) - 2^V + 1 | 2^(V+2W) - 2^V | 2^(-V-W+1) | 1 ≤ w ≤ v-2 |
| (d) | 2^(V+V/2) - 2^V + 1 | 2^(2V-1) - 2^V | 2^(-3V/2+1) | v ≥ 2 |
| (e) | 2^(2V-1) - 2^V + 1 | 2^(2V-1) + 1 | 2^(-2V+1) | v ≥ 1 |

The minimum distance drops at N = 3, 5, 10, 37, 49, 113, 130, 517, 769, 3841, 32513, 32770, 131077, 196609, 983041, … and is constant in between.

## Statements and Lean names

The theorems are in [lean/SobolSep/Statement.lean](lean/SobolSep/Statement.lean), [lean/SobolSep/Table.lean](lean/SobolSep/Table.lean) and [lean/SobolSep/Count.lean](lean/SobolSep/Count.lean), name space `SobolMinDistance`. The lemmas are in the name space `SobolSep`.

| Statement in the paper | Lean name | File |
|---|---|---|
| Formula (1.1), the sequence is well defined | `IsSobol`, `existsUnique_isSobol` | `Statement.lean` |
| Theorem 1.1, Suzuki's conjecture | `minDist_drop_iff` | `Statement.lean`, from `Main.lean` |
| The distances of the pairs (2,4) and (3,5) after Theorem 1.1 | `tie_three_five` | `Statement.lean` |
| Theorem 1.2: the values in Table 1 (`minDist_eq`), and every N ≥ 2 lies in exactly one range (`existsUnique_row`) | `Row`, `minDist_eq`, `existsUnique_row` | `Statement.lean`, `Table.lean` |
| Table 1, columns "initial" and "final" | `TableRow`, `TableRow.opening`, `TableRow.closing` | `Table.lean` |
| Theorem 1.3, bounds | `sepRadius_bounds` | `Statement.lean`, from `Radius.lean` |
| Theorem 1.3, limits | `limsup_sepRadius`, `liminf_mul_sepRadius` | `Statement.lean`, from `Asymptotics.lean` |
| Corollary 1.4 | `numDrops`, `numDrops_isBigO`, with the explicit bound `abs_numDrops_sub_le` for N ≥ 9 | `Count.lean` |
| Formula (2.3), D(N) at the end of a range (e) | `blockEnd`, `numDrops_blockEnd` | `Count.lean` |
| Table (1.2), distances of the candidates (Suzuki's Theorem 4.1) | `dist_i`, `dist_ii`, `dist_iii`, `dist_iv` | `Main.lean`, from `CandA.lean`, `CandB.lean` |
| Proposition 2.1 | `TableRow.eq_closing`, from `Block.lower`; ranges (a)–(e): `pairs_iii`, `pairs_iv2`, `pairs_iv`, `pairs_ii`, `pairs_i` | `Table.lean`, `Main.lean`; `Pairs.lean` |
| Formula (3.2) | `dist_eq` | `Sobol.lean` |
| Lemma 3.1 | (P1) `pas_lo`, `pas_hi`; (P2) `pas_pas`, `pas_ext`; (P3) `pas_one`, `pas_e`; (P4) `pas_last`, second equation inside the proof of `no_same` | `Basic.lean`, `Struct.lean` |
| Lemma 3.2 | `step`, `step_xor`, `step_even` | `Basic.lean` |
| Lemma 4.1 | `two_level`, `near_Lo` | `Struct.lean`, `Pairs.lean` |
| Lemma 4.2 | `no_same` | `Struct.lean` |
| Lemma 4.3 | `shape` | `Struct.lean` |
| Lemma 5.1 | `K_small`, `pas_kel`, `val_kel`; the second line of (5.1) follows with `val_flip'` | `Core.lean` |
| Lemma 5.2 | `core_opp` | `Core.lean` |
| Lemma 5.3 | `core_same` | `Core.lean` |
| Section 6, range (c), exclusion of the two exceptional sums | `no_shape`, `pas_alt` | `Pairs.lean`, `Core.lean` |

`Statement.lean` also contains consequences that the paper does not state as theorems: `candidate_strict` (a candidate is strictly closer than every other pair with indices up to q), `update_iff_candidate` (the conjecture in terms of pairs), `minDist_isLeast` (the minimum is attained), `sepRadius_two_pow` (Suzuki's Theorem 1.1 for N = 2^m), `liminf_sepRadius` (liminf N^(3/4) ρ(N) = 0) and `exponent_limits` (the exponent -log ρ(N) / log N has lower limit 3/4 and upper limit 1).

## How the formal statement reads

The formal statements of the three theorems and the corollary are:

```lean
theorem minDist_drop_iff {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {p q : ℕ} (hq : 4 ≤ q) (hpq : p < q) :
    (minDist x (q + 1) < minDist x q ∧ dist (x p) (x q) = minDist x (q + 1)) ↔
      IsCandidate p q

theorem minDist_eq {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} (h : Row lo hi d)
    {N : ℕ} (h1 : lo ≤ N) (h2 : N ≤ hi) : minDist x N = d

theorem existsUnique_row {N : ℕ} (hN : 2 ≤ N) :
    ∃! r : ℕ × ℕ × ℝ, Row r.1 r.2.1 r.2.2 ∧ r.1 ≤ N ∧ N ≤ r.2.1

theorem sepRadius_bounds {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {N : ℕ} (hN : 2 ≤ N) :
    1 / (4 * (N : ℝ)) < sepRadius x N ∧
      sepRadius x N < 2 ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ (-(3 : ℝ) / 4)

theorem limsup_sepRadius {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    limsup (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * sepRadius x N) atTop = 2 ^ (-(3 : ℝ) / 4)

theorem liminf_mul_sepRadius {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    liminf (fun N : ℕ => (N : ℝ) * sepRadius x N) atTop = 1 / 4

theorem numDrops_isBigO {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    (fun N : ℕ => (numDrops x N : ℝ) - 1 / 2 * Real.logb 2 (Real.logb 2 N) ^ 2) =O[atTop]
      fun N : ℕ => Real.logb 2 (Real.logb 2 N)
```

Conventions, and points where the formal text and the paper differ:

- **Sequence.** The theorems hold for every `x` with `IsSobol x`, and exactly one sequence has this property. That its points lie in [0,1)² is clear from the formula and is not part of the formal statement.
- **Numbering.** The rows and columns of matrices and the digits are numbered from 0, as in the paper. Suzuki numbers them from 1.
- **Norm.** `dist` on `ℝ × ℝ` is the distance of the maximum norm.
- **Minimum.** `minDist x N` is an infimum, attained for N ≥ 2 (`minDist_isLeast`). For N ≤ 1 there is no pair and its value is 0. No theorem uses these N. `sepRadius x N` is `minDist x N / 2`, the ρ(N) of the paper.
- **Candidates.** `IsCandidate` has the condition v > w ≥ 1 for all four families, although (i)–(iii) do not contain w. The paper writes v ≥ 2 for these, which is the same. Subtraction of natural numbers would replace a negative result by 0, which does not occur for v ≥ 2.
- **Table 1.** A range of the paper is called a row in Lean, and the initial and the final candidate are called the opening and the closing candidate. `Row lo hi d` contains the columns N₀, N₁ and δ and the parameters. Its constructors `a`–`e` are the ranges (a)–(e). In `d`, V/2 is written as `2 ^ (v - 1)`, and in `c` the condition is `w + 1 < v`. Lean checks that d(N) = δ for all N in a range, and that every N ≥ 2 lies in exactly one range. `TableRow lo hi d o c` is a range (a)–(e) together with its initial candidate `o` and its final candidate `c`. The entry (ii)₂ in the second line of the table is not part of `TableRow`: Lean has the distance 1/8 of the pair (2, 4) in `tie_three_five`, and uses that (2, 4) is a candidate inside the proof of `Row.drop_after` only. "Exactly one range" means in Lean that the triple (N₀, N₁, δ) is unique. In the paper a range also has a letter and parameters; these are determined by the triple because N₀ increases along the list of the ranges in the proof of Theorem 1.2, and this last step is not in Lean. The form of Theorem 1.3 for d(N) is `sepRadius_bounds` multiplied by 2 and has no Lean statement of its own.
- **Number of drops.** `numDrops x N` is the number of integers n with 2 ≤ n < N and d(n+1) < d(n), the D(N) of the paper. For N ≤ 2 it is 0. `abs_numDrops_sub_le` says that, for N ≥ 9, ℓ = log₂ log₂ N is at least 1 and |D(N) - ℓ²/2| ≤ 6ℓ. The paper states only the O-term. `numDrops_isBigO` follows with the constant 6. `Real.logb 2 (Real.logb 2 N)` has a conventional value for N ≤ 1, which plays no role as N → ∞. The paper counts the ranges before the range of N. Lean shows that D is constant on a range and grows by 1 from the end of a range to the end of the next one, and then uses induction on v. The count is the same.
- **Limits.** `limsup` and `liminf` are real numbers along N → ∞. They have a conventional value for functions that are unbounded in the relevant direction. The proofs verify the boundedness that is needed.
- **Proofs that differ.** The paper cites Suzuki's Theorem 4.1 for the distances of the candidates, the Lean proof computes them. The paper derives the lower bound 1/(4N) from the first coordinates, the Lean proof from Table 1. For the upper bound in Theorem 1.3 the paper cites Suzuki's Corollary 1.2, the Lean proof uses Table 1. The paper cites items (iv)–(vi) of Suzuki's Lemma 3.1 in the proof of its Lemma 3.1, the Lean proof derives the corresponding facts. Nothing cited is assumed in Lean.

## Build and check

Lean 4.35.0-rc3 and Mathlib at commit `0c0318656f00b876a1dbdb3802848ebf787bbbd4` are fixed by `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```
cd lean
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

The last command must list only the axioms `propext`, `Classical.choice` and `Quot.sound` for every theorem. The sources contain no unproved statement and no added axiom.

## Licence

Lean code: Apache 2.0. Text of the paper and of this README: CC BY 4.0.
