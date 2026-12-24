/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Asymptotics

/-! # Main theorems in elementary form

This file states the results with notions of Mathlib only and derives them from the other files.

* `IsSobol x`: the sequence `x : ℕ → ℝ × ℝ` is the two-dimensional Sobol' sequence in
  radical-inverse order (K. Suzuki, arXiv 2508.14803, Definition 2.1). `existsUnique_isSobol`
  shows that exactly one sequence has this property.
* `minDist x N`: the smallest distance between two of the points `x 0, …, x (N-1)`. The metric of
  `ℝ × ℝ` in Mathlib is the maximum metric, so this is the `ℓ^∞` distance.
* `sepRadius x N = minDist x N / 2`: the separation radius.
-/
namespace SobolMinDistance
open Filter Topology

/-- The `m` lowest binary digits of `n`, least significant digit first. -/
def digits (m n : ℕ) : Fin m → ZMod 2 := fun i => ((n / 2 ^ (i : ℕ) : ℕ) : ZMod 2)

/-- The upper triangular Pascal matrix modulo 2, rows and columns numbered from 0. -/
def pascal (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => (((j : ℕ).choose (i : ℕ) : ℕ) : ZMod 2)

/-- `z 0 / 2 + z 1 / 4 + … + z (m-1) / 2^m`, the digits being read as the real numbers 0, 1. -/
noncomputable def radical {m : ℕ} (z : Fin m → ZMod 2) : ℝ :=
  ∑ i, ((z i).val : ℝ) / 2 ^ ((i : ℕ) + 1)

/-- `x` is the two-dimensional Sobol' sequence in radical-inverse order. -/
def IsSobol (x : ℕ → ℝ × ℝ) : Prop :=
  ∀ m n : ℕ, n < 2 ^ m →
    x n = (radical (digits m n), radical ((pascal m).mulVec (digits m n)))

/-- The smallest distance between two of the first `N` points. The infimum is a minimum for
`N ≥ 2`, see `minDist_isLeast`. For `N ≤ 1` there is no pair and the value is 0 by convention. -/
noncomputable def minDist (x : ℕ → ℝ × ℝ) (N : ℕ) : ℝ :=
  sInf {r | ∃ p q, p < q ∧ q < N ∧ r = dist (x p) (x q)}

/-- The `ℓ^∞` separation radius of the first `N` points, half the smallest distance. -/
noncomputable def sepRadius (x : ℕ → ℝ × ℝ) (N : ℕ) : ℝ := minDist x N / 2

/-- The pairs of Suzuki's Theorem 4.1, in the order (i), (ii), (iii), (iv). -/
def IsCandidate (p q : ℕ) : Prop := ∃ v w : ℕ, 1 ≤ w ∧ w < v ∧
  ((p = 1 ∧ q = 2 ^ (2 ^ v - 1) + 1) ∨
   (p = 2 ^ (2 ^ (v - 1) - 1) ∧ q = 2 ^ (2 ^ v - 1) - 2 ^ 2 ^ (v - 1)) ∨
   (p = 2 ^ (2 ^ v + 1) - 8 ∧ q = 2 ^ (2 ^ v + 1) + 4) ∨
   (p = 2 ^ (2 ^ v + 2 ^ w - 1) + 2 ^ (2 ^ v - 1) ∧ q = 2 ^ (2 ^ v + 2 ^ w) - 2 ^ 2 ^ v))

/-! ### Comparison with the working definitions -/

lemma digits_eq (m n : ℕ) (i : Fin m) : digits m n i = SobolSep.dig n i := by
  unfold digits SobolSep.dig
  rw [Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (i : ℕ)) with h | h <;> simp [h]

lemma radical_eq (m : ℕ) (u : ℕ → ZMod 2) :
    radical (fun i : Fin m => u i) = SobolSep.phi m u := by
  unfold radical SobolSep.phi
  rw [Finset.sum_range]

lemma pascal_eq (m n : ℕ) (i : Fin m) :
    (pascal m).mulVec (digits m n) i = SobolSep.pas m (SobolSep.dig n) i := by
  simp only [Matrix.mulVec, dotProduct, SobolSep.pas, pascal, digits_eq]
  rw [Finset.sum_range]

lemma isSobol_sobol : IsSobol SobolSep.sobol := by
  intro m n h
  rw [SobolSep.sobol_eq h, ← radical_eq, ← radical_eq]
  exact Prod.ext (congrArg radical (funext fun i => (digits_eq m n i).symm))
    (congrArg radical (funext fun i => (pascal_eq m n i).symm))

lemma IsSobol.eq {x : ℕ → ℝ × ℝ} (hx : IsSobol x) : x = SobolSep.sobol := by
  funext n
  rw [hx n n Nat.lt_two_pow_self, isSobol_sobol n n Nat.lt_two_pow_self]

lemma sepRadius_eq (N : ℕ) : sepRadius SobolSep.sobol N = SobolSep.sep N := rfl

lemma isCandidate_iff (p q : ℕ) : IsCandidate p q ↔ SobolSep.Candidate p q := by
  constructor
  · rintro ⟨v, w, h1, h2, h | h | h | h⟩
    · exact ⟨v, by omega, .inl h⟩
    · exact ⟨v, by omega, .inr (.inl h)⟩
    · exact ⟨v, by omega, .inr (.inr (.inl h))⟩
    · exact ⟨v, by omega, .inr (.inr (.inr ⟨w, h1, h2, h⟩))⟩
  · rintro ⟨v, hv, h | h | h | ⟨w, h1, h2, h⟩⟩
    · exact ⟨v, 1, le_rfl, by omega, .inl h⟩
    · exact ⟨v, 1, le_rfl, by omega, .inr (.inl h)⟩
    · exact ⟨v, 1, le_rfl, by omega, .inr (.inr (.inl h))⟩
    · exact ⟨v, w, h1, h2, .inr (.inr (.inr h))⟩

/-! ### The theorems -/

/-- Exactly one sequence satisfies the definition of the Sobol' sequence. -/
theorem existsUnique_isSobol : ∃! x, IsSobol x := ⟨_, isSobol_sobol, fun _ h => h.eq⟩

/-- **Suzuki's conjecture.** For `q ≥ 4` the pair `(x_p, x_q)`, `p < q`, is closer than every pair
of points with both indices below `q` if and only if `(p, q)` is one of the candidates. -/
theorem update_iff_candidate {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {p q : ℕ} (hq : 4 ≤ q) :
    (p < q ∧ ∀ p' q', p' < q' → q' < q → dist (x p) (x q) < dist (x p') (x q')) ↔
      IsCandidate p q := by
  rw [hx.eq, isCandidate_iff]; exact SobolSep.suzuki_conjecture hq

/-- A candidate is strictly closer than every other pair with indices up to `q`, also than the other
pairs that contain the point `x_q`. -/
theorem candidate_strict {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {p q : ℕ} (h : IsCandidate p q) :
    p < q ∧ ∀ p' q', p' < q' → q' ≤ q → ¬ (p' = p ∧ q' = q) →
      dist (x p) (x q) < dist (x p') (x q') := by
  rw [isCandidate_iff] at h; rw [hx.eq]; exact h.strict

lemma isLeast_small : ∀ N, 2 ≤ N → N ≤ 4 →
    ∃ d, IsLeast (SobolSep.dists N) d := by
  intro N h2 h4
  interval_cases N
  · exact ⟨_, SobolSep.least_small (c := 4) (by norm_num) (by decide) (by decide)⟩
  · exact ⟨_, SobolSep.least_small (c := 2) (by norm_num) (by decide) (by decide)⟩
  · exact ⟨_, SobolSep.least_small (c := 2) (by norm_num) (by decide) (by decide)⟩

/-- For `N ≥ 2` the number `minDist x N` is attained by a pair and is a lower bound for all pairs. -/
theorem minDist_isLeast {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {r | ∃ p q, p < q ∧ q < N ∧ r = dist (x p) (x q)} (minDist x N) := by
  rw [hx.eq]
  have : ∃ d, IsLeast (SobolSep.dists N) d := by
    rcases Nat.lt_or_ge N 5 with h | h
    · exact isLeast_small N hN (by omega)
    · obtain ⟨_, _, _, d, _, _, _, l⟩ := SobolSep.min_dist_every_N h
      exact ⟨d, l⟩
  obtain ⟨d, hd⟩ := this
  have e : minDist SobolSep.sobol N = d := hd.csInf_eq
  rw [e]; exact hd

/-- **Suzuki's conjecture, in terms of the minimum** (Theorem 1.1 of the paper). For `p < q` and `q ≥ 4`: adding the point
`x_q` strictly lowers the minimum distance, and `(x_p, x_q)` is a pair with the new minimum distance,
if and only if `(p, q)` is one of the candidates. -/
theorem minDist_drop_iff {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {p q : ℕ} (hq : 4 ≤ q) (hpq : p < q) :
    (minDist x (q + 1) < minDist x q ∧ dist (x p) (x q) = minDist x (q + 1)) ↔
      IsCandidate p q := by
  have old := minDist_isLeast hx (N := q) (by omega)
  have new := minDist_isLeast hx (N := q + 1) (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    refine (update_iff_candidate hx hq).mp ⟨hpq, fun p' q' a b => ?_⟩
    rw [h2]; exact h1.trans_le (old.2 ⟨p', q', a, b, rfl⟩)
  · intro h
    have hs := (candidate_strict hx h).2
    have e : dist (x p) (x q) = minDist x (q + 1) := by
      apply le_antisymm
      · obtain ⟨p', q', a, b, c⟩ := new.1
        rw [c]
        by_cases h' : p' = p ∧ q' = q
        · rw [h'.1, h'.2]
        · exact (hs p' q' a (by omega) h').le
      · exact new.2 ⟨p, q, hpq, by omega, rfl⟩
    refine ⟨?_, e⟩
    obtain ⟨p', q', a, b, c⟩ := old.1
    rw [← e, c]; exact hs p' q' a b.le (by omega)

/-- A tie: the pair `(3, 5)` has the same distance as the earlier pair `(2, 4)`. It is not a
candidate, so the word "lowers" must be read strictly. -/
theorem tie_three_five {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    dist (x 3) (x 5) = 1 / 8 ∧ dist (x 2) (x 4) = 1 / 8 := by
  rw [hx.eq]
  refine ⟨?_, SobolSep.dist24⟩
  rw [SobolSep.dist_of (m := 3) (c := 1) (by norm_num) (by norm_num) (by decide)]; norm_num

/-- The rows of Table 1 of the paper: `Row lo hi d` says that `lo..hi` is one of the ranges and `d` its value. -/
inductive Row : ℕ → ℕ → ℝ → Prop
  | two : Row 2 2 (1 / 2)
  | three : Row 3 4 (1 / 4)
  | a (v : ℕ) (hv : 2 ≤ v) : Row (2 ^ (2 ^ v - 1) + 2) (2 ^ (2 ^ v + 1) + 4) (1 / 2 ^ 2 ^ v)
  | b (v : ℕ) (hv : 2 ≤ v) :
      Row (2 ^ (2 ^ v + 1) + 5) (2 ^ (2 ^ v + 2) - 2 ^ 2 ^ v) (3 / 2 ^ (2 ^ v + 2))
  | c (v w : ℕ) (hw : 1 ≤ w) (hwv : w + 1 < v) :
      Row (2 ^ (2 ^ v + 2 ^ w) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ v + 2 ^ (w + 1)) - 2 ^ 2 ^ v)
        (2 / 2 ^ (2 ^ v + 2 ^ w))
  | d (v : ℕ) (hv : 2 ≤ v) :
      Row (2 ^ (2 ^ v + 2 ^ (v - 1)) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ (v + 1) - 1) - 2 ^ 2 ^ v)
        (2 / 2 ^ (2 ^ v + 2 ^ (v - 1)))
  | e (v : ℕ) (hv : 1 ≤ v) :
      Row (2 ^ (2 ^ (v + 1) - 1) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ (v + 1) - 1) + 1)
        (2 / 2 ^ 2 ^ (v + 1))

/-- **Exact minimum distance, values** (Theorem 1.2 of the paper). On each range of the table the minimum distance is constant
and has the value given there. -/
theorem minDist_eq {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} (h : Row lo hi d)
    {N : ℕ} (h1 : lo ≤ N) (h2 : N ≤ hi) : minDist x N = d := by
  rw [hx.eq]
  have key : IsLeast (SobolSep.dists N) d → minDist SobolSep.sobol N = d := fun l => l.csInf_eq
  apply key
  cases h with
  | two =>
    obtain rfl : N = 2 := by omega
    have := SobolSep.least_small (N := 2) (c := 4) (by norm_num) (by decide) (by decide)
    norm_num at this ⊢; exact this
  | three =>
    have : IsLeast (SobolSep.dists N) (((2 : ℕ) : ℝ) / 2 ^ 3) := by
      obtain rfl | rfl : N = 3 ∨ N = 4 := by omega
      · exact SobolSep.least_small (by norm_num) (by decide) (by decide)
      · exact SobolSep.least_small (by norm_num) (by decide) (by decide)
    norm_num at this ⊢; exact this
  | a v hv => exact (SobolSep.Block.i v hv).isLeast h1 h2
  | b v hv => exact (SobolSep.Block.iii v hv).isLeast h1 h2
  | c v w hw hwv => exact (SobolSep.Block.iv v w hw hwv).isLeast h1 h2
  | d v hv =>
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1 ⊢
    exact (SobolSep.Block.iv' w (by omega)).isLeast h1 h2
  | e v hv => exact (SobolSep.Block.ii v hv).isLeast h1 h2

/-- **Exact minimum distance, coverage** (Theorem 1.2 of the paper). Every `N ≥ 2` lies in one of the ranges of the table. -/
theorem exists_row {N : ℕ} (hN : 2 ≤ N) : ∃ lo hi d, Row lo hi d ∧ lo ≤ N ∧ N ≤ hi := by
  rcases Nat.lt_or_ge N 5 with h | h
  · rcases Nat.lt_or_ge N 3 with h3 | h3
    · exact ⟨_, _, _, .two, hN, by omega⟩
    · exact ⟨_, _, _, .three, h3, by omega⟩
  · obtain ⟨lo, hi, pc, d, b, h1, h2⟩ := SobolSep.exists_block h
    refine ⟨lo, hi, d, ?_, h1, h2⟩
    cases b with
    | i v hv => exact .a v hv
    | iii v hv => exact .b v hv
    | iv v w hw hwv => exact .c v w hw hwv
    | iv' w hw => exact .d (w + 1) (by omega)
    | ii v hv => exact .e v hv

/-- **Two-sided bounds** (Theorem 1.3 of the paper) for every `N ≥ 2`:
`1/(4N) < sepRadius x N < 2^(-3/4) N^(-3/4)`. -/
theorem sepRadius_bounds {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {N : ℕ} (hN : 2 ≤ N) :
    1 / (4 * (N : ℝ)) < sepRadius x N ∧
      sepRadius x N < 2 ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
  rw [hx.eq, sepRadius_eq]
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have := SobolSep.sep_lower hN
    linarith
  · have h := SobolSep.sep_upper_rpow hN
    have h3 : (0 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring] at h ⊢
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, lt_div_iff₀ h3, mul_comm]
    exact h

/-- **The constant `2^(-3/4)` is sharp** (Theorem 1.3 of the paper): it is the upper limit of `N^(3/4) sepRadius x N`. -/
theorem limsup_sepRadius {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    limsup (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * sepRadius x N) atTop = 2 ^ (-(3 : ℝ) / 4) := by
  rw [hx.eq]; exact SobolSep.limsup_sep

/-- The lower limit of `N^(3/4) sepRadius x N` is 0. -/
theorem liminf_sepRadius {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    liminf (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * sepRadius x N) atTop = 0 := by
  rw [hx.eq]; exact SobolSep.liminf_sep

/-- **The constant `1/4` is sharp** (Theorem 1.3 of the paper): it is the lower limit of `N * sepRadius x N`. -/
theorem liminf_mul_sepRadius {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    liminf (fun N : ℕ => (N : ℝ) * sepRadius x N) atTop = 1 / 4 := by
  rw [hx.eq]; exact SobolSep.liminf_sep_linear

/-- The decay exponent `-log (sepRadius x N) / log N` has lower limit `3/4` and upper limit 1. -/
theorem exponent_limits {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    liminf (fun N : ℕ => -Real.log (sepRadius x N) / Real.log N) atTop = 3 / 4 ∧
      limsup (fun N : ℕ => -Real.log (sepRadius x N) / Real.log N) atTop = 1 := by
  rw [hx.eq]; exact ⟨SobolSep.liminf_expo, SobolSep.limsup_expo⟩

/-- **Suzuki's Theorem 1.1** (`N = 2^m`), recovered from the table. -/
theorem sepRadius_two_pow {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    (∀ v : ℕ, sepRadius x (2 ^ 2 ^ v) = 1 / 2 ^ (2 ^ v + 1)) ∧
    (∀ v : ℕ, 1 ≤ v → sepRadius x (2 ^ (2 ^ v - 1)) = 1 / 2 ^ 2 ^ v) ∧
    (∀ v w c : ℕ, w < v → c < 2 ^ w → 2 ^ v + 2 ^ w + c + 1 ≠ 2 ^ (v + 1) →
      sepRadius x (2 ^ (2 ^ v + 2 ^ w + c)) = 1 / 2 ^ (2 ^ v + 2 ^ w)) := by
  rw [hx.eq]
  exact ⟨SobolSep.suzuki_1_1_a, fun _ h => SobolSep.suzuki_1_1_b h,
    fun _ _ _ h1 h2 h3 => SobolSep.suzuki_1_1_c h1 h2 h3⟩

end SobolMinDistance
