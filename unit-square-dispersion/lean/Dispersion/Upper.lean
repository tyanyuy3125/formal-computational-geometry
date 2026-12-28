/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Defs

/-!
# Upper bound for the planar dispersion constant

`N * minDisp N ≤ 1.8945` for every `N ≥ 10^10`, and `N * minDisp N ≤ (2 + √5)/√5 + ε` for all large `N`.
The constant `(2 + √5)/√5 = φ³/√5 = 1.894427…` is the known upper bound (golden / Fibonacci lattice; Kritzinger–Wiart,
Dumitrescu–Tkadlec). The proof here is self-contained and uses the definitions of `Dispersion.Defs` only.

Proof. `L = {(a + bφ, a + bψ) : a, b ∈ ℤ}`, `φ, ψ = (1 ± √5)/2`.
1. (`base`) An open box of width `w ∈ (1, φ]` and height `h` with `w h > φ³ = 2 + √5` contains a point of `L`: then
   `w + h > 2 + √5`, the points of `L` lie on the lines `y = x - b√5`, some `b` gives a line that meets the box in a segment
   whose projection is longer than 1, and the points on a line have spacing `(1, 1)`.
2. (`Q_up`, `Q_down`) `(x, y) ↦ (φ x, ψ y)` maps `L` onto itself, so the width may be normalised to `(1, φ]`.
3. (`pts_card`) The square `[0, R]²` contains at most `R²/√5 + R + 2` points of `L` (count along the lines `b = const`).
4. Scale to the unit square, fill up to exactly `N` points.
-/

open Finset

namespace Dispersion
namespace Upper

/-- `√5`. -/
noncomputable def s : ℝ := Real.sqrt 5
/-- The golden ratio. -/
noncomputable def φ : ℝ := (1 + s) / 2
/-- Its conjugate. -/
noncomputable def ψ : ℝ := (1 - s) / 2

lemma s_sq : s * s = 5 := Real.mul_self_sqrt (by norm_num)
lemma s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)
lemma s_gt : 2.236067 < s := by
  have h := s_sq
  have h0 := s_pos
  by_contra hc
  push Not at hc
  nlinarith
lemma s_lt : s < 2.236068 := by
  have h := s_sq
  have h0 := s_pos
  by_contra hc
  push Not at hc
  nlinarith

lemma φψ : φ * ψ = -1 := by unfold φ ψ; linear_combination (-1 / 4 : ℝ) * s_sq
lemma φ_sub_ψ : φ - ψ = s := by unfold φ ψ; ring
lemma φ_add_ψ : φ + ψ = 1 := by unfold φ ψ; ring
lemma φ_pos : 0 < φ := by unfold φ; linarith [s_pos]
lemma ψ_neg : ψ < 0 := by unfold ψ; linarith [s_gt]
lemma φ_gt_one : 1 < φ := by unfold φ; linarith [s_gt]
lemma φ_sq : φ * φ = φ + 1 := by unfold φ; linear_combination (1 / 4 : ℝ) * s_sq
lemma ψ_sq : ψ * ψ = ψ + 1 := by unfold ψ; linear_combination (1 / 4 : ℝ) * s_sq

/-- The golden lattice. -/
def InL (x y : ℝ) : Prop := ∃ a b : ℤ, x = a + b * φ ∧ y = a + b * ψ

lemma InL.up {x y : ℝ} (h : InL x y) : InL (φ * x) (ψ * y) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨b, a + b, ?_, ?_⟩
  · push_cast; linear_combination (b : ℝ) * φ_sq
  · push_cast; linear_combination (b : ℝ) * ψ_sq

lemma InL.down {x y : ℝ} (h : InL x y) : InL (-ψ * x) (-φ * y) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨b - a, a, ?_, ?_⟩
  · push_cast; linear_combination (-(a : ℝ)) * φ_add_ψ - (b : ℝ) * φψ
  · push_cast; linear_combination (-(a : ℝ)) * φ_add_ψ - (b : ℝ) * φψ

lemma int_in_Ioo (l u : ℝ) (h : l + 1 < u) : ∃ n : ℤ, l < n ∧ (n : ℝ) < u := by
  refine ⟨⌊l⌋ + 1, ?_, ?_⟩
  · push_cast; exact Int.lt_floor_add_one l
  · push_cast; linarith [Int.floor_le l]

/-- Step 1: boxes of width in `(1, φ]`. -/
lemma base (x0 y0 w h : ℝ) (hw1 : 1 < w) (hw : w ≤ φ) (hA : 2 + s < w * h) :
    ∃ x y, InL x y ∧ x0 < x ∧ x < x0 + w ∧ y0 < y ∧ y < y0 + h := by
  have hs := s_sq
  have hs0 := s_pos
  have hsg := s_gt
  have hw' : w ≤ (1 + s) / 2 := hw
  have h1 : 0 ≤ (w - (1 + s) / 2) * (w - (3 + s) / 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h2 : (2 + s) * w < w * (w + h) := by nlinarith
  have h3 : 2 + s < w + h := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ w)
    linarith
  have hh : 1 < h := by linarith
  obtain ⟨b, hb1, hb2⟩ := int_in_Ioo ((1 - h - y0 + x0) / s) ((w - 1 - y0 + x0) / s) (by
    have e : (w - 1 - y0 + x0) / s - (1 - h - y0 + x0) / s = (w + h - 2) / s := by ring
    have : 1 < (w + h - 2) / s := by rw [lt_div_iff₀ hs0]; linarith
    linarith)
  rw [div_lt_iff₀ hs0] at hb1
  rw [lt_div_iff₀ hs0] at hb2
  have hm : max x0 (y0 + b * s) + 1 < min (x0 + w) (y0 + b * s + h) := by
    rcases max_choice x0 (y0 + b * s) with e1 | e1 <;>
      rcases min_choice (x0 + w) (y0 + b * s + h) with e2 | e2 <;> rw [e1, e2] <;> linarith
  obtain ⟨a, ha1, ha2⟩ := int_in_Ioo (max x0 (y0 + b * s) - b * φ)
    (min (x0 + w) (y0 + b * s + h) - b * φ) (by linarith)
  have l1 := le_max_left x0 (y0 + b * s)
  have l2 := le_max_right x0 (y0 + b * s)
  have u1 := min_le_left (x0 + w) (y0 + b * s + h)
  have u2 := min_le_right (x0 + w) (y0 + b * s + h)
  have e : (b : ℝ) * ψ = b * φ - b * s := by rw [← φ_sub_ψ]; ring
  exact ⟨a + b * φ, a + b * ψ, ⟨a, b, rfl, rfl⟩, by linarith, by linarith, by linarith, by linarith⟩

/-- Boxes of width in `(φ^n, φ^(n+1)]` and area above `φ³ = 2 + √5` contain a lattice point. -/
def Q (n : ℤ) : Prop :=
  ∀ x0 y0 w h : ℝ, φ ^ n < w → w ≤ φ ^ (n + 1) → 2 + s < w * h →
    ∃ x y, InL x y ∧ x0 < x ∧ x < x0 + w ∧ y0 < y ∧ y < y0 + h

lemma Q_zero : Q 0 := by
  intro x0 y0 w h h1 h2 hA
  rw [zpow_zero] at h1
  rw [zero_add, zpow_one] at h2
  exact base x0 y0 w h h1 h2 hA

lemma Q_up (n : ℤ) (hn : Q n) : Q (n + 1) := by
  intro x0 y0 w h h1 h2 hA
  have hφ := φ_pos
  have hψ := ψ_neg
  have hφψ := φψ
  have e1 : φ ^ (n + 1) = φ ^ n * φ := zpow_add_one₀ hφ.ne' n
  have e2 : φ ^ (n + 1 + 1) = φ ^ (n + 1) * φ := zpow_add_one₀ hφ.ne' (n + 1)
  rw [e1] at h1
  rw [e2] at h2
  have c1 : φ ^ n < -ψ * w := by
    have k : φ ^ n * φ * ψ = -φ ^ n := by rw [mul_assoc, hφψ]; ring
    have := mul_pos (neg_pos.2 hψ) (sub_pos.2 h1)
    nlinarith
  have c2 : -ψ * w ≤ φ ^ (n + 1) := by
    have k : φ ^ (n + 1) * φ * ψ = -φ ^ (n + 1) := by rw [mul_assoc, hφψ]; ring
    have := mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hψ.le)
    nlinarith
  have c3 : 2 + s < -ψ * w * (φ * h) := by
    have : -ψ * w * (φ * h) = w * h := by linear_combination (-(w * h)) * hφψ
    rw [this]; exact hA
  obtain ⟨x, y, hL, hx1, hx2, hy1, hy2⟩ := hn (-ψ * x0) (-φ * (y0 + h)) (-ψ * w) (φ * h) c1 c2 c3
  refine ⟨φ * x, ψ * y, hL.up, ?_, ?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hx1 hφ
    have e : φ * (-ψ * x0) = x0 := by linear_combination (-x0) * hφψ
    linarith
  · have := mul_lt_mul_of_pos_left hx2 hφ
    have e : φ * (-ψ * x0 + -ψ * w) = x0 + w := by linear_combination (-(x0 + w)) * hφψ
    linarith
  · have := mul_lt_mul_of_neg_left hy2 hψ
    have e : ψ * (-φ * (y0 + h) + φ * h) = y0 := by linear_combination (-y0) * hφψ
    linarith
  · have := mul_lt_mul_of_neg_left hy1 hψ
    have e : ψ * (-φ * (y0 + h)) = y0 + h := by linear_combination (-(y0 + h)) * hφψ
    linarith

lemma Q_down (n : ℤ) (hn : Q n) : Q (n - 1) := by
  intro x0 y0 w h h1 h2 hA
  have hφ := φ_pos
  have hψ := ψ_neg
  have hφψ := φψ
  have en : φ ^ n = φ ^ (n - 1) * φ := by
    have := zpow_add_one₀ hφ.ne' (n - 1)
    rwa [sub_add_cancel] at this
  rw [sub_add_cancel] at h2
  have c1 : φ ^ n < φ * w := by
    rw [en]
    have := mul_lt_mul_of_pos_left h1 hφ
    linarith
  have c2 : φ * w ≤ φ ^ (n + 1) := by
    rw [zpow_add_one₀ hφ.ne' n]
    have := mul_le_mul_of_nonneg_left h2 hφ.le
    linarith
  have c3 : 2 + s < φ * w * (-ψ * h) := by
    have : φ * w * (-ψ * h) = w * h := by linear_combination (-(w * h)) * hφψ
    rw [this]; exact hA
  obtain ⟨x, y, hL, hx1, hx2, hy1, hy2⟩ := hn (φ * x0) (ψ * (y0 + h)) (φ * w) (-ψ * h) c1 c2 c3
  have hφn : -φ < 0 := by linarith
  refine ⟨-ψ * x, -φ * y, hL.down, ?_, ?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hx1 (neg_pos.2 hψ)
    have e : -ψ * (φ * x0) = x0 := by linear_combination (-x0) * hφψ
    linarith
  · have := mul_lt_mul_of_pos_left hx2 (neg_pos.2 hψ)
    have e : -ψ * (φ * x0 + φ * w) = x0 + w := by linear_combination (-(x0 + w)) * hφψ
    linarith
  · have := mul_lt_mul_of_neg_left hy2 hφn
    have e : -φ * (ψ * (y0 + h) + -ψ * h) = y0 := by linear_combination (-y0) * hφψ
    linarith
  · have := mul_lt_mul_of_neg_left hy1 hφn
    have e : -φ * (ψ * (y0 + h)) = y0 + h := by linear_combination (-(y0 + h)) * hφψ
    linarith

lemma Q_all (n : ℤ) : Q n :=
  Int.induction_on n Q_zero (fun _ ih => Q_up _ ih) (fun _ ih => Q_down _ ih)

/-- **Every open box of area greater than `φ³ = 2 + √5` contains a point of the golden lattice.** -/
theorem lattice_point (x0 y0 w h : ℝ) (hw : 0 < w) (hA : 2 + s < w * h) :
    ∃ x y, InL x y ∧ x0 < x ∧ x < x0 + w ∧ y0 < y ∧ y < y0 + h := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hw φ_gt_one
  exact Q_all n x0 y0 w h hn1 hn2 hA

/-! ### The lattice points of the square `[0, s r]²`, scaled to the unit square -/

/-- Index pairs `(b, a)`. -/
noncomputable def idx (r : ℝ) : Finset (Σ _ : ℤ, ℤ) :=
  (Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ)).sigma (fun b =>
    Finset.Icc ⌈max (-(b : ℝ) * φ) (-(b : ℝ) * ψ)⌉ ⌊min (s * r - b * φ) (s * r - b * ψ)⌋)

open Classical in
/-- The points of the golden lattice in `[0, s r]²`, divided by `s r`. -/
noncomputable def pts (r : ℝ) : Finset (ℝ × ℝ) :=
  (idx r).image (fun z : (Σ _ : ℤ, ℤ) => (((z.2 : ℝ) + z.1 * φ) / (s * r), ((z.2 : ℝ) + z.1 * ψ) / (s * r)))

lemma pts_inSquare (r : ℝ) (hr : 0 < r) : InSquare (pts r) := by
  have hR : 0 < s * r := mul_pos s_pos hr
  intro p hp
  obtain ⟨⟨b, a⟩, hz, rfl⟩ := mem_image.1 hp
  obtain ⟨-, ha⟩ := mem_sigma.1 hz
  obtain ⟨ha1, ha2⟩ := mem_Icc.1 ha
  have ha1' := Int.ceil_le.1 ha1
  have ha2' := Int.le_floor.1 ha2
  have l1 := le_max_left (-(b : ℝ) * φ) (-(b : ℝ) * ψ)
  have l2 := le_max_right (-(b : ℝ) * φ) (-(b : ℝ) * ψ)
  have u1 := min_le_left (s * r - b * φ) (s * r - b * ψ)
  have u2 := min_le_right (s * r - b * φ) (s * r - b * ψ)
  refine ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).2 (by linarith),
    div_nonneg (by linarith) hR.le, (div_le_one hR).2 (by linarith)⟩

lemma int_le_natfloor (b : ℤ) (r : ℝ) (h : (b : ℝ) ≤ r) : b ≤ (⌊r⌋₊ : ℤ) := by
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (Int.natCast_nonneg _)
  · lift b to ℕ using hb.le
    exact_mod_cast Nat.le_floor (by exact_mod_cast h)

lemma pts_complete (r : ℝ) (hr : 0 < r) (a b : ℤ) (h1 : (0 : ℝ) ≤ a + b * φ) (h2 : (a : ℝ) + b * φ ≤ s * r)
    (h3 : (0 : ℝ) ≤ a + b * ψ) (h4 : (a : ℝ) + b * ψ ≤ s * r) :
    (((a : ℝ) + b * φ) / (s * r), ((a : ℝ) + b * ψ) / (s * r)) ∈ pts r := by
  have e : (b : ℝ) * φ - b * ψ = b * s := by rw [← φ_sub_ψ]; ring
  have hb1 : (b : ℝ) ≤ r := le_of_mul_le_mul_left (by linarith : s * (b : ℝ) ≤ s * r) s_pos
  have hb2 : ((-b : ℤ) : ℝ) ≤ r := by
    push_cast
    exact le_of_mul_le_mul_left (by linarith : s * (-(b : ℝ)) ≤ s * r) s_pos
  refine mem_image.2 ⟨⟨b, a⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨?_, int_le_natfloor b r hb1⟩,
    mem_Icc.2 ⟨Int.ceil_le.2 (max_le (by linarith) (by linarith)),
      Int.le_floor.2 (le_min (by linarith) (by linarith))⟩⟩, rfl⟩
  have := int_le_natfloor (-b) r hb2
  linarith

lemma toNat_real_le (z : ℤ) (c : ℝ) (hc : 0 ≤ c) (h : (z : ℝ) ≤ c) : ((z.toNat : ℕ) : ℝ) ≤ c := by
  rcases le_or_gt 0 z with hz | hz
  · have h1 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    have h2 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast h1
    rw [h2]; exact h
  · have h1 : z.toNat = 0 := by omega
    rw [h1]; simpa using hc

lemma sum_sym (c t : ℝ) (B : ℕ) :
    ∑ b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (c - t * |(b : ℝ)|) = (2 * B + 1) * c - t * B * (B + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hI : Finset.Icc (-((B + 1 : ℕ) : ℤ)) ((B + 1 : ℕ) : ℤ) =
        insert ((B : ℤ) + 1) (insert (-((B : ℤ) + 1)) (Finset.Icc (-(B : ℤ)) (B : ℤ))) := by
      ext x
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    have n1 : ((B : ℤ) + 1) ∉ insert (-((B : ℤ) + 1)) (Finset.Icc (-(B : ℤ)) (B : ℤ)) := by
      simp only [mem_insert, mem_Icc]
      omega
    have n2 : (-((B : ℤ) + 1)) ∉ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      simp only [mem_Icc]
      omega
    have a1 : |(((B : ℤ) + 1 : ℤ) : ℝ)| = (B : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have a2 : |((-((B : ℤ) + 1) : ℤ) : ℝ)| = (B : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [hI, sum_insert n1, sum_insert n2, ih, a1, a2]
    push_cast
    ring

/-- Step 3: the number of lattice points in the square. -/
lemma pts_card (r : ℝ) (hr : 0 ≤ r) : ((pts r).card : ℝ) ≤ s * r ^ 2 + s * r + 2 := by
  have hs0 := s_pos
  have hsg := s_gt
  have hB1 : ((⌊r⌋₊ : ℕ) : ℝ) ≤ r := Nat.floor_le hr
  have hB2 : r < ((⌊r⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one r
  have hB0 : (0 : ℝ) ≤ ((⌊r⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((pts r).card : ℝ) ≤ ((idx r).card : ℝ) := by
    unfold pts
    exact_mod_cast card_image_le
  have h2 : ((idx r).card : ℝ) = ∑ b ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ),
      (((Finset.Icc ⌈max (-(b : ℝ) * φ) (-(b : ℝ) * ψ)⌉ ⌊min (s * r - b * φ) (s * r - b * ψ)⌋).card : ℕ) : ℝ) := by
    unfold idx
    rw [card_sigma, Nat.cast_sum]
  have h3 : ∑ b ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ),
      (((Finset.Icc ⌈max (-(b : ℝ) * φ) (-(b : ℝ) * ψ)⌉ ⌊min (s * r - b * φ) (s * r - b * ψ)⌋).card : ℕ) : ℝ) ≤
      ∑ b ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ), ((s * r + 1) - s * |(b : ℝ)|) := by
    refine sum_le_sum (fun b hb => ?_)
    obtain ⟨hb1, hb2⟩ := mem_Icc.1 hb
    have hb1' : -((⌊r⌋₊ : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hb2' : (b : ℝ) ≤ ((⌊r⌋₊ : ℕ) : ℝ) := by exact_mod_cast hb2
    have habs : |(b : ℝ)| ≤ r := (abs_le.2 ⟨hb1', hb2'⟩).trans hB1
    have hsabs : s * |(b : ℝ)| ≤ s * r := mul_le_mul_of_nonneg_left habs hs0.le
    rw [Int.card_Icc]
    refine toNat_real_le _ _ (by linarith) ?_
    push_cast
    have l1 := le_max_left (-(b : ℝ) * φ) (-(b : ℝ) * ψ)
    have l2 := le_max_right (-(b : ℝ) * φ) (-(b : ℝ) * ψ)
    have u1 := min_le_left (s * r - b * φ) (s * r - b * ψ)
    have u2 := min_le_right (s * r - b * φ) (s * r - b * ψ)
    have f1 := Int.floor_le (min (s * r - b * φ) (s * r - b * ψ))
    have f2 := Int.le_ceil (max (-(b : ℝ) * φ) (-(b : ℝ) * ψ))
    have e : (b : ℝ) * φ - b * ψ = b * s := by rw [← φ_sub_ψ]; ring
    rcases abs_cases (b : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  rw [sum_sym] at h3
  have h4 : (2 * ((⌊r⌋₊ : ℕ) : ℝ) + 1) * (s * r + 1) - s * ((⌊r⌋₊ : ℕ) : ℝ) * (((⌊r⌋₊ : ℕ) : ℝ) + 1) ≤
      s * r ^ 2 + s * r + 2 := by
    nlinarith [mul_nonneg hs0.le (sq_nonneg (r - ((⌊r⌋₊ : ℕ) : ℝ))),
      mul_nonneg (by linarith : (0 : ℝ) ≤ s - 2) hB0]
  linarith

/-- Step 4a: a set that contains all lattice points has small dispersion. -/
lemma disp_le (r : ℝ) (hr : 0 < r) (P : Finset (ℝ × ℝ)) (hP : pts r ⊆ P) :
    disp P ≤ (2 + s) / (s * r) ^ 2 := by
  have hR : 0 < s * r := mul_pos s_pos hr
  have hs0 := s_pos
  have h0 : EmptyBox P 0 0 0 0 := by
    refine ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩
    rintro p - ⟨h1, h2, -⟩
    linarith
  refine csSup_le ⟨_, 0, 0, 0, 0, h0, rfl⟩ ?_
  rintro A ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
  by_contra hc
  push Not at hc
  have hpos : 0 < (2 + s) / (s * r) ^ 2 := div_pos (by linarith) (by positivity)
  have hba : 0 < b - a := by
    by_contra hn
    have : b - a = 0 := le_antisymm (not_lt.1 hn) (sub_nonneg.2 h2)
    rw [this, zero_mul] at hc
    linarith
  rw [div_lt_iff₀ (by positivity)] at hc
  have hA : 2 + s < s * r * (b - a) * (s * r * (d - c)) := by
    have : s * r * (b - a) * (s * r * (d - c)) = (b - a) * (d - c) * (s * r) ^ 2 := by ring
    rw [this]; exact hc
  obtain ⟨x, y, ⟨a', b', rfl, rfl⟩, hx1, hx2, hy1, hy2⟩ :=
    lattice_point (s * r * a) (s * r * c) (s * r * (b - a)) (s * r * (d - c)) (mul_pos hR hba) hA
  have hRa : 0 ≤ s * r * a := mul_nonneg hR.le h1
  have hRb : s * r * b ≤ s * r := mul_le_of_le_one_right hR.le h3
  have hRc : 0 ≤ s * r * c := mul_nonneg hR.le h4
  have hRd : s * r * d ≤ s * r := mul_le_of_le_one_right hR.le h6
  have hmem := hP (pts_complete r hr a' b' (by linarith) (by linarith) (by linarith) (by linarith))
  refine h7 _ hmem ⟨?_, ?_, ?_, ?_⟩
  · show a < ((a' : ℝ) + b' * φ) / (s * r)
    rw [lt_div_iff₀ hR]; linarith
  · show ((a' : ℝ) + b' * φ) / (s * r) < b
    rw [div_lt_iff₀ hR]; linarith
  · show c < ((a' : ℝ) + b' * ψ) / (s * r)
    rw [lt_div_iff₀ hR]; linarith
  · show ((a' : ℝ) + b' * ψ) / (s * r) < d
    rw [div_lt_iff₀ hR]; linarith

/-- Step 4b: a set in the square can be filled up to exactly `N` points. -/
lemma card_fill (P0 : Finset (ℝ × ℝ)) (hsq : InSquare P0) (N : ℕ) (h : P0.card ≤ N) :
    ∃ P : Finset (ℝ × ℝ), P0 ⊆ P ∧ InSquare P ∧ P.card = N := by
  classical
  let Sq : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
  have hinf : Sq.Infinite := by
    have h1 : ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Icc 0 1).Infinite :=
      (Set.Icc_infinite zero_lt_one).image (fun x _ y _ hxy => (Prod.mk.inj hxy).1)
    refine h1.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2, le_rfl, zero_le_one⟩
  have hd : (Sq \ (P0 : Set (ℝ × ℝ))).Infinite := hinf.sdiff P0.finite_toSet
  obtain ⟨t, ht, htc⟩ := hd.exists_subset_card_eq (N - P0.card)
  refine ⟨P0 ∪ t, subset_union_left, ?_, ?_⟩
  · intro p hp
    rcases mem_union.1 hp with h' | h'
    · exact hsq p h'
    · exact (ht (mem_coe.2 h')).1
  · rw [card_union_of_disjoint (disjoint_left.2 fun p hp ht' => (ht (mem_coe.2 ht')).2 (mem_coe.2 hp)), htc]
    omega

/-- The bound in closed form, with the point set: if `N = √5 t²` with `t > 1`, some set of exactly `N` points of the unit
square has `N * disp P ≤ ((2 + √5)/√5) (t/(t-1))²`. -/
theorem key_set (N : ℕ) (t : ℝ) (ht : 1 < t) (hN : s * t ^ 2 = N) :
    ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N ∧ (N : ℝ) * disp P ≤ (2 + s) / s * (t / (t - 1)) ^ 2 := by
  have hs0 := s_pos
  have hsg := s_gt
  have hr : 0 < t - 1 := by linarith
  have hc := pts_card (t - 1) hr.le
  have hcard : (pts (t - 1)).card ≤ N := by
    have : ((pts (t - 1)).card : ℝ) ≤ (N : ℝ) := by
      rw [← hN]
      nlinarith [mul_pos hs0 hr]
    exact_mod_cast this
  obtain ⟨P, hsub, hsq, hPc⟩ := card_fill (pts (t - 1)) (pts_inSquare _ hr) N hcard
  have h2 := disp_le (t - 1) hr P hsub
  refine ⟨P, hsq, hPc, ?_⟩
  calc (N : ℝ) * disp P ≤ (N : ℝ) * ((2 + s) / (s * (t - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    _ = (2 + s) / s * (t / (t - 1)) ^ 2 := by
        rw [← hN]
        field_simp

/-- The same for `minDisp`. -/
theorem key (N : ℕ) (t : ℝ) (ht : 1 < t) (hN : s * t ^ 2 = N) :
    (N : ℝ) * minDisp N ≤ (2 + s) / s * (t / (t - 1)) ^ 2 := by
  obtain ⟨P, hsq, hPc, hP⟩ := key_set N t ht hN
  have h1 : minDisp N ≤ disp P :=
    csInf_le ⟨0, by rintro A ⟨P', -, -, rfl⟩; exact disp_nonneg P'⟩ ⟨P, hsq, hPc, rfl⟩
  exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans hP

/-- **Upper bound with an explicit set.** For every `N ≥ 10^10` there are `N` distinct points of the unit square such that
every open axis-parallel box inside the square without one of the points has area at most `1.8945 / N`. -/
theorem exists_point_set (N : ℕ) (hN : 10 ^ 10 ≤ N) :
    ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N ∧
      ∀ a b c d : ℝ, EmptyBox P a b c d → (N : ℝ) * ((b - a) * (d - c)) ≤ 1.8945 := by
  have hs0 := s_pos
  have hsg := s_gt
  have hsl := s_lt
  have hN' : 10000000000 ≤ N := by norm_num at hN; exact hN
  have hNr : (10000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'
  have ht0 : 0 ≤ Real.sqrt (N / s) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (N / s) ^ 2 = N / s := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg N) hs0.le)
  have hst : s * Real.sqrt (N / s) ^ 2 = N := by rw [ht2]; field_simp
  generalize Real.sqrt (N / s) = t at ht0 ht2 hst
  have ht : 60000 ≤ t := by
    by_contra hc
    push Not at hc
    have h1 : t ^ 2 < 3600000000 := by nlinarith
    have h2 : s * t ^ 2 ≤ 2.236068 * t ^ 2 := mul_le_mul_of_nonneg_right hsl.le (sq_nonneg t)
    linarith
  obtain ⟨P, hsq, hPc, hk⟩ := key_set N t (by linarith) hst
  have hfin : (2 + s) / s * (t / (t - 1)) ^ 2 ≤ 1.8945 := by
    have htm : 0 < t - 1 := by linarith
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 0.8945 * s - 2 - 0.00016) (sq_nonneg t),
      mul_nonneg (by linarith : (0 : ℝ) ≤ t - 60000) (by linarith : (0 : ℝ) ≤ t),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2.236068 - s) (by linarith : (0 : ℝ) ≤ t)]
  refine ⟨P, hsq, hPc, fun a b c d hE => ?_⟩
  exact (mul_le_mul_of_nonneg_left (area_le_disp hE) (Nat.cast_nonneg N)).trans (hk.trans hfin)

/-- **Upper bound.** `N * minDisp N ≤ 1.8945` for every `N ≥ 10^10`. -/
theorem minDisp_upper_bound (N : ℕ) (hN : 10 ^ 10 ≤ N) : (N : ℝ) * minDisp N ≤ 1.8945 := by
  obtain ⟨P, hsq, hPc, hP⟩ := exists_point_set N hN
  have h1 : minDisp N ≤ disp P :=
    csInf_le ⟨0, by rintro A ⟨P', -, -, rfl⟩; exact disp_nonneg P'⟩ ⟨P, hsq, hPc, rfl⟩
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) hN
    exact_mod_cast this
  have h2 : disp P ≤ 1.8945 / N := by
    have h0 : EmptyBox P 0 0 0 0 := by
      refine ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩
      rintro p - ⟨h1, h2, -⟩
      linarith
    refine csSup_le ⟨_, 0, 0, 0, 0, h0, rfl⟩ ?_
    rintro A ⟨a, b, c, d, hE, rfl⟩
    rw [le_div_iff₀ hN0]
    have := hP a b c d hE
    linarith
  calc (N : ℝ) * minDisp N ≤ (N : ℝ) * (1.8945 / N) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hN0.le
    _ = 1.8945 := by field_simp

/-- **Asymptotic form.** For every `ε > 0`, `N * minDisp N ≤ (2 + √5)/√5 + ε` for all large `N`
(`(2 + √5)/√5 = φ³/√5 = 1.894427…`). -/
theorem minDisp_upper_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) * minDisp N ≤ (2 + Real.sqrt 5) / Real.sqrt 5 + ε := by
  have hs0 := s_pos
  have hsg := s_gt
  have hsl := s_lt
  refine ⟨⌈3 * (2 + 6 / ε) ^ 2⌉₊, fun N hN => ?_⟩
  have hNr : 3 * (2 + 6 / ε) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have ht0 : 0 ≤ Real.sqrt (N / s) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (N / s) ^ 2 = N / s := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg N) hs0.le)
  have hst : s * Real.sqrt (N / s) ^ 2 = N := by rw [ht2]; field_simp
  generalize Real.sqrt (N / s) = t at ht0 ht2 hst
  have hq : 0 < 6 / ε := div_pos (by norm_num) hε
  have ht : 2 + 6 / ε ≤ t := by
    by_contra hc
    push Not at hc
    have h1 : t ^ 2 < (2 + 6 / ε) ^ 2 := by nlinarith
    have h2 : s * t ^ 2 ≤ 3 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
    linarith
  have htm : 1 ≤ t - 1 := by linarith
  have hk := key N t (by linarith) hst
  refine hk.trans ?_
  show (2 + s) / s * (t / (t - 1)) ^ 2 ≤ (2 + s) / s + ε
  -- `(t/(t-1))² ≤ 1 + 3/(t-1)` and `(2+s)/s ≤ 2`
  have hu : 0 < t - 1 := by linarith
  have e1 : t / (t - 1) = 1 + 1 / (t - 1) := by field_simp; ring
  have hv : 1 / (t - 1) ≤ 1 := by rw [div_le_one hu]; exact htm
  have hv0 : 0 < 1 / (t - 1) := by positivity
  have hv2 : 6 / (t - 1) ≤ ε := by
    rw [div_le_iff₀ hu]
    have : 6 / ε ≤ t - 1 := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have e2 : 6 / (t - 1) = 6 * (1 / (t - 1)) := by ring
  have hc2 : (2 + s) / s ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
  have hc0 : 0 < (2 + s) / s := by positivity
  rw [e1]
  generalize 1 / (t - 1) = v at hv hv0 hv2 e2
  generalize (2 + s) / s = K at hc2 hc0
  nlinarith [mul_nonneg hv0.le (by linarith : (0 : ℝ) ≤ 1 - v), mul_nonneg hc0.le hv0.le,
    mul_nonneg (mul_nonneg hc0.le hv0.le) (by linarith : (0 : ℝ) ≤ 1 - v),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - K) hv0.le]

end Upper
end Dispersion
