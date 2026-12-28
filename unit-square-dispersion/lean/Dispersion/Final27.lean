/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Core27
import Dispersion.UpperAll

/-! The constant of the planar dispersion: `N * minDisp N → (2 + √5)/√5 = φ³/√5`. -/

open Finset Filter Topology

namespace Dispersion

/-- Move the points a little: distinct coordinates, open square, and the empty boxes grow by at most `ε`. -/
lemma generic27 {P : Finset (ℝ × ℝ)} (hP : InSquare P) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' : Finset (ℝ × ℝ), P'.card = P.card ∧ (∀ z ∈ P', 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1) ∧
      (∀ z ∈ P', ∀ w ∈ P', z.1 = w.1 → z = w) ∧ (∀ z ∈ P', ∀ w ∈ P', z.2 = w.2 → z = w) ∧
      ∀ x0 x1 y0 y1, EmptyBox P' x0 x1 y0 y1 → (x1 - x0) * (y1 - y0) ≤ disp P + ε := by
  classical
  let bad1 : Finset ℝ := (P ×ˢ P).image (fun u => -(u.1.1 - u.2.1) / ((u.1.2 - u.2.2) - 4 * (u.1.1 - u.2.1)))
  let bad2 : Finset ℝ := (P ×ˢ P).image (fun u => -(u.1.2 - u.2.2) / ((u.1.1 - u.2.1) - 4 * (u.1.2 - u.2.2)))
  have hδ : (0:ℝ) < min (1/8) (ε/16) := lt_min (by norm_num) (by positivity)
  obtain ⟨t, ht, htb⟩ := ((Set.Ioo_infinite hδ).sdiff (bad1 ∪ bad2).finite_toSet).nonempty
  obtain ⟨t0, t1⟩ := ht
  have t2 : t < 1/8 := t1.trans_le (min_le_left _ _)
  have t3 : t < ε/16 := t1.trans_le (min_le_right _ _)
  rw [mem_coe, mem_union, not_or] at htb
  -- a linear equation in `t`
  have lin : ∀ p q : ℝ, (1 - 4 * t) * p + t * q = 0 → t ≠ -p / (q - 4 * p) → p = 0 ∧ q = 0 := by
    intro p q h hne
    by_cases hz : q - 4 * p = 0
    · have h1 : p = 0 := by linear_combination h - t * hz
      exact ⟨h1, by rw [h1] at hz; linarith⟩
    · exact absurd (by rw [eq_div_iff hz]; linear_combination h) hne
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (t + (1 - 4 * t) * z.1 + t * z.2, t + (1 - 4 * t) * z.2 + t * z.1)
  have f1 : ∀ z ∈ P, ∀ w ∈ P, (f z).1 = (f w).1 → z = w := by
    intro z hz w hw h
    have := lin (z.1 - w.1) (z.2 - w.2) (by simp only [f] at h; linear_combination h) (fun h' =>
      htb.1 (mem_image.2 ⟨(z, w), mem_product.2 ⟨hz, hw⟩, h'.symm⟩))
    exact Prod.ext (by linarith [this.1]) (by linarith [this.2])
  have f2 : ∀ z ∈ P, ∀ w ∈ P, (f z).2 = (f w).2 → z = w := by
    intro z hz w hw h
    have := lin (z.2 - w.2) (z.1 - w.1) (by simp only [f] at h; linear_combination h) (fun h' =>
      htb.2 (mem_image.2 ⟨(z, w), mem_product.2 ⟨hz, hw⟩, h'.symm⟩))
    exact Prod.ext (by linarith [this.2]) (by linarith [this.1])
  refine ⟨P.image f, card_image_of_injOn (fun z hz w hw h => f1 z hz w hw (by rw [h])), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2, h3, h4⟩ := hP p hp
    simp only [f]
    have e1 : 0 ≤ (1 - 4 * t) * p.1 := mul_nonneg (by linarith) h1
    have e2 : 0 ≤ (1 - 4 * t) * p.2 := mul_nonneg (by linarith) h3
    have e3 : (1 - 4 * t) * p.1 ≤ 1 - 4 * t := mul_le_of_le_one_right (by linarith) h2
    have e4 : (1 - 4 * t) * p.2 ≤ 1 - 4 * t := mul_le_of_le_one_right (by linarith) h4
    have e5 : 0 ≤ t * p.1 := mul_nonneg t0.le h1
    have e6 : 0 ≤ t * p.2 := mul_nonneg t0.le h3
    have e7 : t * p.1 ≤ t := mul_le_of_le_one_right t0.le h2
    have e8 : t * p.2 ≤ t := mul_le_of_le_one_right t0.le h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro z hz w hw h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    rw [f1 p hp q hq h]
  · intro z hz w hw h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    rw [f2 p hp q hq h]
  · intro x0 x1 y0 y1 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hdn := disp_nonneg P
    have w1 : x1 - x0 ≤ 1 := by linarith
    have w2 : y1 - y0 ≤ 1 := by linarith
    by_cases hs : 8 * t ≤ x1 - x0 ∧ 8 * t ≤ y1 - y0
    · have hbox : EmptyBox P (x0 + 4 * t) (x1 - 4 * t) (y0 + 4 * t) (y1 - 4 * t) := by
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
        rintro p hp ⟨g1, g2, g3, g4⟩
        obtain ⟨k1, k2, k3, k4⟩ := hP p hp
        refine h7 (f p) (mem_image_of_mem f hp) ?_
        simp only [f]
        have e1 := mul_nonneg t0.le k1
        have e2 := mul_nonneg t0.le k3
        have e3 : t * p.1 ≤ t := mul_le_of_le_one_right t0.le k2
        have e4 : t * p.2 ≤ t := mul_le_of_le_one_right t0.le k4
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have := area_le_disp hbox
      nlinarith
    · rcases not_and_or.1 hs with h | h
      · push Not at h
        have : (x1 - x0) * (y1 - y0) ≤ (x1 - x0) * 1 := mul_le_mul_of_nonneg_left w2 (by linarith)
        linarith
      · push Not at h
        have : (x1 - x0) * (y1 - y0) ≤ 1 * (y1 - y0) := mul_le_mul_of_nonneg_right w1 (by linarith)
        linarith

lemma finish27 {η L B e S x : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 8) (Lp : 0 < L) (r1 : 8 * B = η * L) (r2 : B * e ≤ η)
    (r3 : S * B = 1 - 8 * η) (q : x ≤ η) (key : (1 - η) * (1 - x) * L ≤ B * (8 + (S + e) * L)) : False := by
  have l1 : (1 - η) * (1 - η) * L ≤ (1 - η) * (1 - x) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) Lp.le
  have l2 : (1 - η) * (1 - η) * L = L - 2 * (η * L) + η ^ 2 * L := by ring
  have l3 : 0 ≤ η ^ 2 * L := by positivity
  have r4 : B * (8 + (S + e) * L) = 8 * B + S * B * L + B * e * L := by ring
  have r5 : B * e * L ≤ η * L := mul_le_mul_of_nonneg_right r2 Lp.le
  have r6 : (1 - 8 * η) * L = L - 8 * (η * L) := by ring
  rw [r4, r3, r1, r6] at key
  have : 0 < η * L := by positivity
  linarith

/-- **Lower bound with the golden constant.** -/
theorem minDisp_lower27 {B : ℝ} (hB : B < (2 + √5) / √5) : ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ N * minDisp N := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  rcases le_or_gt B 0 with hB0 | hB0
  · refine ⟨0, fun N _ => hB0.trans (mul_nonneg (Nat.cast_nonneg N) ?_)⟩
    exact Real.sInf_nonneg (by rintro A ⟨P, -, -, rfl⟩; exact disp_nonneg P)
  have hSB : S27 * B < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hB
    have hS0 : 0 < S27 := by unfold S27; linarith
    have h1 : B * √5 * (√5 - 2) < 1 := by nlinarith
    have : S27 * B = B * √5 * (√5 - 2) := by unfold S27; linear_combination (-B) * w3
    linarith
  set η := (1 - S27 * B) / 8 with hη
  have η0 : 0 < η := by rw [hη]; linarith
  have η1 : η ≤ 1 / 8 := by
    have : 0 ≤ S27 * B := mul_nonneg (by unfold S27; linarith) hB0.le
    rw [hη]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (B / η))
  have hK1 : (1:ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK2 : B / η < K := (le_max_right _ _).trans_lt hK
  have hK0 : 0 < K := by exact_mod_cast (zero_lt_one.trans hK1)
  have hKB : B / K ≤ η := by
    rw [div_le_iff₀ (by linarith)]; rw [div_lt_iff₀ η0] at hK2; linarith
  set s1 := η / K with hs1
  have s1p : 0 < s1 := by positivity
  have hKs : K * s1 = η := by rw [hs1]; field_simp
  set L := 8 * B / η with hL
  have Lp : 0 < L := by positivity
  set s0 := s1 * Real.exp (-L) with hs0
  have s0p : 0 < s0 := by positivity
  have s01 : s0 ≤ s1 := mul_le_of_le_one_right s1p.le (Real.exp_le_one_iff.2 (by linarith))
  have hlog : Real.log s1 - Real.log s0 = L := by
    rw [hs0, Real.log_mul s1p.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / (η * s0))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN1
  have hNN : (N₀:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  by_contra hcon
  push Not at hcon
  have hlt : minDisp N < B / N := by rw [lt_div_iff₀ hNr]; linarith
  obtain ⟨Pc, hPc1, hPc2⟩ := exists_config N
  have hne : {A | ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N ∧ A = disp P}.Nonempty := ⟨disp Pc, Pc, hPc1, hPc2, rfl⟩
  obtain ⟨A, ⟨P, hP, hcard, rfl⟩, hA⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨P', g1, g2, g3, g4, g5⟩ := generic27 hP (sub_pos.2 hA)
  have ha0 : 0 ≤ B / N := by positivity
  have small : 2 * (B / N) ≤ η * s0 := by
    have h1 : 2 * B / (η * s0) < N := hN₀.trans_le hNN
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [mul_div_assoc', div_le_iff₀ hNr]; linarith
  have key := core27 g2 g3 g4 ha0 (fun x0 x1 y0 y1 h => by have := g5 x0 x1 y0 y1 h; linarith) hK0 s0p s01
    (by rw [hKs]; linarith) (small.trans (by nlinarith))
  rw [hlog, hKs, g1, hcard, div_mul_cancel₀ _ hNr.ne'] at key
  have q : 2 * (B / N) / s0 ≤ η := by rw [div_le_iff₀ s0p]; exact small
  have r1 : 8 * B = η * L := by rw [hL]; field_simp
  have r2 : B * (be27 / K) ≤ η := by
    have : B * (be27 / K) = be27 * (B / K) := by ring
    rw [this]
    have h2 : 0 ≤ B / K := by positivity
    nlinarith
  have r3 : S27 * B = 1 - 8 * η := by rw [hη]; ring
  exact finish27 η0 η1 Lp r1 r2 r3 q key

/-- **Main theorem.** `N * minDisp N` converges to `(2 + √5)/√5`. -/
theorem minDisp_tendsto27 : Tendsto (fun N : ℕ => (N : ℝ) * minDisp N) atTop (𝓝 ((2 + √5) / √5)) := by
  rw [tendsto_order]
  constructor
  · intro B hB
    obtain ⟨B', h1, h2⟩ := exists_between hB
    obtain ⟨N₀, h⟩ := minDisp_lower27 h2
    exact eventually_atTop.2 ⟨N₀, fun N hN => h1.trans_le (h N hN)⟩
  · intro B hB
    refine Eventually.of_forall (fun N => lt_of_le_of_lt ?_ hB)
    have h := minDisp_upper_all N
    have hnn : 0 ≤ minDisp N := Real.sInf_nonneg (by rintro A ⟨P, -, -, rfl⟩; exact disp_nonneg P)
    linarith

/-- The constant is `φ³/√5`. -/
theorem gold_const27 : (2 + √5) / √5 = Real.goldenRatio ^ 3 / √5 := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  congr 1
  have hφ : (Real.goldenRatio : ℝ) = (1 + √5) / 2 := rfl
  rw [hφ]
  linear_combination (-(3 + √5) / 8) * w3

/-- For every `ε > 0` and all large `N`: every set of `N` points of the unit square has an empty box of area `≥ (φ³/√5 - ε)/N`. -/
theorem all_sets27 {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P : Finset (ℝ × ℝ), InSquare P → P.card = N →
    (Real.goldenRatio ^ 3 / √5 - ε) / N ≤ disp P := by
  obtain ⟨N₀, h⟩ := minDisp_lower27 (B := Real.goldenRatio ^ 3 / √5 - ε) (by rw [gold_const27]; linarith)
  refine ⟨max N₀ 1, fun N hN P hP hc => ?_⟩
  have hN1 : (0:ℝ) < N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have h1 := h N ((le_max_left _ _).trans hN)
  have h2 : minDisp N ≤ disp P := csInf_le ⟨0, by rintro A ⟨P, -, -, rfl⟩; exact disp_nonneg P⟩ ⟨P, hP, hc, rfl⟩
  rw [div_le_iff₀ hN1]
  nlinarith

end Dispersion
