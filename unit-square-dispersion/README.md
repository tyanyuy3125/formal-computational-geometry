# Golden lattices have asymptotically optimal dispersion in the unit square: for all large N, every set of N points leaves an empty axis-parallel box of area at least about 1.8944/N

## What is proved

Place N points in the unit square [0,1]². How large an empty axis-parallel rectangle (box) must remain? The area of the largest empty box is the *dispersion* of the point set, and disp(N) is its infimum over all sets of N points. This is the planar "largest empty box" or "maximum empty rectangle" problem, studied by Rote and Tichy, Dumitrescu and Jiang, Bukh and Chao, and Kritzinger and Wiart.

**Theorem.** N · disp(N) converges to φ³/√5 = 1 + 2/√5 = 1.894427…, where φ = (1 + √5)/2 is the golden ratio. Golden lattices attain the limit: for every N there is an open axis-parallel square that contains exactly N points of the lattice {(m + nφ, m + n(1 − φ)) : m, n integers}, and if P_N denotes these points scaled to the unit square, then N · disp(P_N) converges to the same number φ³/√5. A golden lattice is this lattice or an image of it under a scaling and a translation.

This determines the constant c₂ = lim N · disp(N) for open axis-parallel boxes in the unit square. The best published bounds were 1.50476 ≤ c₂ (Bukh and Chao) and c₂ ≤ φ³/√5 (Kritzinger and Wiart, [arXiv 2007.02297](https://arxiv.org/abs/2007.02297)); an unpublished manuscript of Yu and Sun states c₂ ≥ 1.5059. Kritzinger and Wiart conjectured that φ³/√5 is optimal. The lower bound for arbitrary point sets, proved here, settles their conjecture.

Two consequences in the plane:

- **Sets in the plane.** If every empty box of a plane set has area at most A, then for every ε > 0 every sufficiently large axis-parallel square of side R contains at least (φ³/√5 − ε) R²/A points of the set.
- **Periodic sets.** If every empty box of a finite union of translates of a lattice has area at most A, then A times the number of translates is at least φ³/√5 times the covolume of the lattice. The golden lattice gives equality.

The theorem, with its statement on golden lattices, and both consequences are checked in Lean 4 with Mathlib; in the first consequence the size from which a square is large enough depends only on A and ε, not on the set. The theorem is a limit; it names no N from which a given lower bound holds.

Author: Tianyu Huang, MIT CSAIL, tianyuh@mit.edu. The paper is [paper.pdf](paper.pdf).

## What was already proved, and what is new here

"Found" refers to a search of arXiv listings, OpenAlex and Semantic Scholar citation lists, Zenodo, HAL, Crossref and the web on 27 December 2026.

| Theorem of the paper | Proved before? | Machine-checked before? | What is new here |
|---|---|---|---|
| 1.1, the limit exists | Yes: Dumitrescu and Jiang, Computational Geometry Column 60 (2014), as described by Bukh and Chao, Section 1 | None found | Nothing; the paper also obtains it from its two bounds |
| 1.1, upper bound: limit ≤ φ³/√5 | Yes: Kritzinger and Wiart, J. Complexity 63 (2021), Theorem 4 | Yes, for the lower limit: `dispersion_liminf_le` in Google DeepMind's formalisation of Dumitrescu and Tkadlec, arXiv 2106.07459 (repository formal-papers-2021) | Nothing in the constant; the paper uses the golden lattice itself |
| 1.1 (ii), golden lattice sets with exactly N points for every N | In part. The area φ³ of the largest empty boxes of the lattice: Lachmann and Wiart, [arXiv 2109.11222](https://arxiv.org/abs/2109.11222), Theorem 5.1. They also remark (Section 1), without a written proof, that the points of the scaled lattice in the unit square, roughly n in number, give N · disp(P) → φ³/√5. Point sets with the same limit along the Fibonacci numbers: Kritzinger and Wiart, Theorem 4. Lachmann, reported in Kritzinger and Wiart, Section 5: the same limit for the points of a rotated square grid in [0,R]², as R → ∞ | None found | Exactly N points for every N, a complete proof for these sets, and the optimality, which follows from the lower bound |
| 1.1, lower bound: limit ≥ φ³/√5 | Weaker constants: 5/4 (Dumitrescu and Jiang, Algorithmica 66, 2013); 1.50476 (Bukh and Chao, IMRN 2022, no. 18, Theorem 3); 1.5059 stated by Yu and Sun, "Larger empty axis-parallel boxes", unpublished manuscript, 2023 | None found | New to our knowledge; it proves the conjecture of Kritzinger and Wiart (their Section 5) |
| 1.2, plane sets | None found | None found | New to our knowledge; a consequence of 1.1 |
| 1.3, one point per cell, and equality | Yes: Lachmann and Wiart, J. Complexity 76 (2023), [arXiv 2109.11222](https://arxiv.org/abs/2109.11222), Theorem 5.1, for all plane lattices. Same constant for nθ mod 1: Graham and van Lint, Canad. J. Math. 20 (1968), Theorem 2 | None found | Nothing |
| 1.3, several points per cell | None found | None found | New to our knowledge; a consequence of 1.2 |

## Statements and Lean names

Name space `Dispersion`; the files are in the folder [lean/Dispersion](lean/Dispersion).

The module `Statement.lean` repeats the main theorems, each proved by the theorem named in the table below:

| Statement in the paper | Name in `Statement.lean` | Proved by |
|---|---|---|
| Theorem 1.1 (i) | `dispersion_constant` | `minDisp_tendsto27`, `gold_const27` |
| Theorem 1.1 (ii) | `golden_sets_exist`; `golden_sets_optimal` | `golden_exists`; `golden_optimal` |
| Theorem 1.2 | `plane_sets` | `plane_uniform` |
| Theorem 1.3, inequality; equality | `periodic_sets`; `periodic_sets_golden` (this lattice, A = φ³), `periodic_sets_sharp` (some lattice) | `periodic28`; `golden_lattice_sharp`, `golden_sharp28` |

All statements of the paper:

| Statement in the paper | Lean name | File |
|---|---|---|
| Section 1, empty box, disp(P), disp(N) | `EmptyBox`, `disp`, `InSquare`, `minDisp` | `Defs.lean` |
| Theorem 1.1 (i) | `minDisp_tendsto27`, with `gold_const27` | `Final27.lean` |
| Theorem 1.1 (ii), a square with exactly N points; the limit | `golden_exists`; `golden_optimal` | `GoldenSets.lean` |
| Theorem 1.1, lower bound alone | `minDisp_lower27`; for all sets: `all_sets27` | `Final27.lean` |
| Theorem 1.2 | `plane_uniform`; with R₀ chosen after the set: `plane28` | `PlaneUniform.lean`; `Plane28.lean` |
| Theorem 1.3, inequality; equality | `periodic28`; `golden_lattice_sharp` (this lattice, A = φ³), `golden_sharp28` (some lattice) | `Plane28.lean` |
| Remark after Theorem 1.3 (vector on an axis) | not formalised | |
| Lemma 2.1 | `generic27` | `Final27.lean` |
| Setting of Section 2: choice of j; pairs | `pigeon27`; `pairs27`, `PairData27` | `Core27.lean`, `Sweep27.lean` |
| Lemma 2.2 | `len_eq27` (only the length formula of part (i)); the rest of (i) and part (ii) have no statement of their own and are used inside `core27`, `cover27` and `count_alive27` | `Core27.lean`, `Sweep27.lean` |
| Lemma 2.3 | `count_alive27`, `cover27`, `count_born27` | `Sweep27.lean` |
| Lemma 3.1 | `ker_full27` (inequality only) | `PairInt27.lean` |
| Proposition 3.2 | `two_ineq27` | `Pair27.lean` |
| Proposition 4.1; (4.1) | `core27`; `ker_cut27` (one pair) | `Core27.lean`, `PairInt27.lean` |
| Lemma 4.2 | `Upper.lattice_point` | `Upper.lean` |
| Lemma 4.3 (i); (ii) | `golden_exists_sqrt2`; `golden_disp_le`, `golden_card` (constant 4+2√5 in place of 3) | `GoldenSets.lean` |

Two more files, `Fekete.lean` and `UpperAll.lean`, and the rest of `Upper.lean` give the upper bound in the form used by `minDisp_tendsto27`.

## How the formal statement reads

```lean
def EmptyBox (P : Finset (ℝ × ℝ)) (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ ∀ p ∈ P, ¬ (a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)
def emptyAreas (P : Finset (ℝ × ℝ)) : Set ℝ := {A | ∃ a b c d, EmptyBox P a b c d ∧ A = (b - a) * (d - c)}
noncomputable def disp (P : Finset (ℝ × ℝ)) : ℝ := sSup (emptyAreas P)
def InSquare (P : Finset (ℝ × ℝ)) : Prop := ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1
noncomputable def minDisp (N : ℕ) : ℝ := sInf {A | ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N ∧ A = disp P}

theorem minDisp_tendsto27 : Tendsto (fun N : ℕ => (N : ℝ) * minDisp N) atTop (𝓝 ((2 + √5) / √5))
theorem gold_const27 : (2 + √5) / √5 = Real.goldenRatio ^ 3 / √5
theorem dispersion_constant : Tendsto (fun N : ℕ => (N : ℝ) * minDisp N) atTop (𝓝 (Real.goldenRatio ^ 3 / √5))

def GoldenIn (x y R : ℝ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ q : ℝ × ℝ, q ∈ P ↔ (0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1) ∧
    ∃ a b : ℤ, x + R * q.1 = a + b * ((1 + √5) / 2) ∧ y + R * q.2 = a + b * ((1 - √5) / 2)

theorem golden_exists : ∃ t : ℝ, ∀ N : ℕ, ∃ R : ℝ, 0 < R ∧ ∃ P : Finset (ℝ × ℝ), GoldenIn t 0 R P ∧ P.card = N
theorem golden_optimal {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y R : ℝ, 0 < R → ∀ P : Finset (ℝ × ℝ), GoldenIn x y R P →
    P.card = N → |(N : ℝ) * disp P - Real.goldenRatio ^ 3 / √5| ≤ ε

def BoxesLe28 (P : Set (ℝ × ℝ)) (A : ℝ) : Prop :=
  ∀ a b c d : ℝ, a ≤ b → c ≤ d → (∀ p ∈ P, ¬ (a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)) → (b - a) * (d - c) ≤ A
def CoversSq28 (P : Set (ℝ × ℝ)) (F : Finset (ℝ × ℝ)) (x y R : ℝ) : Prop :=
  ∀ p ∈ P, x ≤ p.1 → p.1 ≤ x + R → y ≤ p.2 → p.2 ≤ y + R → p ∈ F
def Per28 (F : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ f ∈ F, ∃ m n : ℤ, z = (f.1 + m * u.1 + n * v.1, f.2 + m * u.2 + n * v.2)}

theorem plane_uniform (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ P : Set (ℝ × ℝ), BoxesLe28 P A → ∀ R ≥ R₀, ∀ x y : ℝ, ∀ F : Finset (ℝ × ℝ), CoversSq28 P F x y R →
      (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ A * F.card

theorem periodic28 {F : Finset (ℝ × ℝ)} {u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) {A : ℝ}
    (h : BoxesLe28 (Per28 F u v) A) : Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| ≤ A * F.card

theorem golden_sharp28 : ∃ (u v : ℝ × ℝ) (A : ℝ), u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ BoxesLe28 (Per28 {(0, 0)} u v) A ∧
    Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| = A * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ)

theorem golden_lattice_sharp :
    BoxesLe28 (Per28 {(0, 0)} (1, 1) (Real.goldenRatio, 1 - Real.goldenRatio)) (Real.goldenRatio ^ 3) ∧
    Real.goldenRatio ^ 3 / √5 * |1 * (1 - Real.goldenRatio) - 1 * Real.goldenRatio| =
      Real.goldenRatio ^ 3 * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ)
```

In words:

- `minDisp_tendsto27`: the sequence N · minDisp N converges to (2+√5)/√5; `gold_const27` says that this number is φ³/√5, and `dispersion_constant` joins the two. It gives no inequality for a single N, and it says nothing about the shape of good sets.
- `golden_exists`: there is a real t such that for every natural number N there are R > 0 and a set P of exactly N points that consists of all points of the golden lattice in the open square (t, t+R) × (0, R), scaled to the open unit square.
- `golden_optimal`: for every ε > 0 there is N₀ such that for every N ≥ N₀, every open axis-parallel square anywhere in the plane, and the set P of all golden lattice points in it, scaled to the unit square: if P has exactly N points, then N · disp P differs from φ³/√5 by at most ε. It does not say that P is a best set of N points for any N.
- `plane_uniform`: for every real A and every ε > 0 there is R₀ > 0 such that for every set P in the plane for which every box without a point of P has area at most A, for every closed axis-parallel square of side R ≥ R₀ and every finite set F containing the points of P in the square, (φ³/√5 − ε) R² ≤ A |F|.
- `periodic28`: for every finite F, all linearly independent u, v and every real A such that every box without a point of F + ℤu + ℤv has area at most A, φ³/√5 times |det(u,v)| is at most A |F|.
- `golden_sharp28`: there are linearly independent u, v and a real A such that every box without a point of ℤu + ℤv has area at most A, with equality in the inequality above for F = {0}.
- `golden_lattice_sharp`: every box without a point of the golden lattice ℤ(1, 1) + ℤ(φ, 1 − φ) has area at most φ³, and φ³/√5 times |1·(1 − φ) − 1·φ|, the covolume of this lattice, equals φ³ times the number of elements of {0}.

Differences between the paper and the formal text:

1. **Boxes.** Boxes are open in both; points on the boundary are allowed. In Lean a box may be degenerate (a = b or c = d), with area 0; in the paper the intervals are nonempty. This does not change the supremum. The set of areas is nonempty and bounded, so `sSup` and `sInf` are the true supremum and infimum.
2. **Constant.** The limit is written (2+√5)/√5 in `minDisp_tendsto27` and φ³/√5 in `dispersion_constant` and in the paper.
3. **Theorem 1.2, the order of the quantifiers.** The paper and `plane_uniform` agree: R₀ is chosen from A and ε, before P. The auxiliary `plane28`, which is used for `periodic28`, chooses R₀ after P; it is proved on its own and also follows from `plane_uniform`. The proofs use different values of R₀.
4. **Theorem 1.2, other points.** The paper assumes A > 0, which Lean does not; for A < 0 no set satisfies the hypothesis, and for A = 0 the formal statement still says that no finite set F contains the points of P in a large square when ε < φ³/√5. The paper counts the points of P in the square; Lean bounds the size of every finite F that contains them. If the square has infinitely many points of P, there is no such F and Lean says nothing; in the paper the claim is trivial then.
5. **Theorem 1.3, hypothesis.** `periodic28` has no hypothesis on vectors on the axes. For a lattice with such a vector `BoxesLe28` is false for every A, so the theorem is empty there. F may be empty in Lean, and then `BoxesLe28` is false for every A as well. Elements of F that are congruent modulo the lattice are counted separately in both.
6. **Theorem 1.3, equality.** The paper and `golden_lattice_sharp` name the lattice and A = φ³; `golden_sharp28` asserts only that some u, v, A give equality.
7. **Theorem 1.1, golden sets.** The paper and `golden_exists_sqrt2` take the corner (√2, 0); `golden_exists` asserts only that some corner (t, 0) works for all N. `golden_optimal` states the limit in ε form, uniformly over all squares, which contains the statement for each choice of squares. `golden_exists` includes N = 0, the paper has N ≥ 1. The integers a, b of `GoldenIn` are m, n in the paper. The term "golden lattice" for scaled and translated copies has no definition of its own in Lean; `GoldenIn` has the position and the side of the square as parameters. In the area count the paper has the constant 3, Lean a larger one. The upper bound inside `minDisp_tendsto27` uses the lattice points in a square together with arbitrary further points; the paper uses the sets P_N.
8. **Lemma 3.1.** The paper states the integral as an equation; `ker_full27` states only that it is at most 0.
9. **Proposition 4.1.** Lean allows a = 0. `ker_cut27` bounds the integral for each pair, for arbitrary limits.
10. **End of the proof of Theorem 1.1.** The paper takes s₀ = N^(−3/4), s₁ = N^(−1/4) and lets N and then K tend to infinity. Lean fixes B < φ³/√5, chooses K, s₀ and s₁ from B alone, and derives a contradiction from N · minDisp N < B for large N.
11. **Lemma 2.3.** `count_alive27` and `cover27` are the inequalities for one position of the strip; the paper states them integrated over the position, and Lean integrates inside `core27`. `count_born27` has the number of points in the lowest strip in place of N/K; the choice of j enters in `core27`. The bound 4N has no statement of its own.

## Build and check

Lean 4.35.0-rc3 and Mathlib at commit `0c0318656f00b876a1dbdb3802848ebf787bbbd4` are fixed by `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```
cd lean
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

The last command must list only `propext`, `Classical.choice` and `Quot.sound` for every theorem. The sources contain no unproved statement, no added axiom and no evaluation by compiled code.

## Licence

Lean code: Apache 2.0 (file [LICENSE](../LICENSE) at the repository root). Text of the paper and of this README: CC BY 4.0.

## Responsibility

The author, Tianyu Huang, has checked the results in this folder and takes full responsibility for them. The proofs and the text were developed with assistance from Claude (Anthropic).
