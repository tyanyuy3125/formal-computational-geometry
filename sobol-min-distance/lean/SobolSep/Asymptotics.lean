/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Radius

/-! # Upper and lower limits

The upper limit of `N^(3/4) q` is `2^(-3/4)`, the lower limit is 0, the lower limit of `N q` is
`1/4`, and the exponent `-log q / log N` has lower limit `3/4` and upper limit 1. The first and the
third limit are in Theorem 1.3 of the paper. -/
namespace SobolSep
open Finset Filter Topology

lemma quarter_rpow {x : ℝ} (hx : 0 ≤ x) : (x^4)^((1:ℝ)/4) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma cube_quarter {x : ℝ} (hx : 0 ≤ x) : (x^3)^((1:ℝ)/4) = x^((3:ℝ)/4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma norm_eq {N : ℕ} (hN : 2 ≤ N) :
    (N:ℝ)^((3:ℝ)/4) * sep N = ((N:ℝ)^3 * sep N^4)^((1:ℝ)/4) := by
  rw [Real.mul_rpow (by positivity) (by positivity), quarter_rpow (sep_pos hN).le,
    cube_quarter (by positivity)]

/-- the constant `2^{-3/4}` -/
lemma const_eq : ((1:ℝ)/8)^((1:ℝ)/4) = 2^(-(3:ℝ)/4) := by
  rw [show (1:ℝ)/8 = 2^(-(3:ℝ)) by rw [Real.rpow_neg (by norm_num)]; norm_num,
    ← Real.rpow_mul (by norm_num)]; norm_num

/-- `q(Q_N) < 2^{-3/4} N^{-3/4}` for every `N ≥ 2`. -/
theorem sep_upper_rpow {N : ℕ} (hN : 2 ≤ N) :
    (N:ℝ)^((3:ℝ)/4) * sep N < 2^(-(3:ℝ)/4) := by
  rw [norm_eq hN, ← const_eq]
  exact Real.rpow_lt_rpow (by have := sep_pos hN; positivity) (sep_upper hN) (by norm_num)

/-- counts just before a large drop of `q` (largest `N^{3/4} q`): `N = M^2/2 - M`,
`M = 2^{2^(k+2)}` -/
def peakN (k : ℕ) : ℕ := 2^(2^(k+3)-1) - 2^(2^(k+2))
/-- counts just after a drop of `q` (smallest `N q`): `N = M/2 + 2`, `M = 2^{2^(k+2)}` -/
def dropN (k : ℕ) : ℕ := 2^(2^(k+2)-1) + 2

lemma tendsto_M (c : ℕ) : Tendsto (fun k : ℕ => (2:ℝ)^(2^(k+c))) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat c))

lemma bad_cast (k : ℕ) : (peakN k : ℝ) = (2^(2^(k+2)))^2/2 - 2^(2^(k+2)) := by
  have hV := four_le (v := k+2) (by omega)
  have e1 : 2^(k+3) = 2^(k+2) + 2^(k+2) := by ring
  have h1 := pow_half (L := 2^(k+3)) Nat.one_le_two_pow
  have h2 : ((2^(2^(k+3)) : ℕ) : ℝ) = 2 * ((2^(2^(k+3)-1) : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (2:ℝ)^(2^(k+3)) = 2^(2^(k+2)) * 2^(2^(k+2)) := by rw [e1, pow_add]
  rw [peakN, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast at h2 ⊢
  linarith

lemma good_cast (k : ℕ) : (dropN k : ℝ) = 2^(2^(k+2))/2 + 2 := by
  have h1 := pow_half (L := 2^(k+2)) Nat.one_le_two_pow
  have h2 : ((2^(2^(k+2)) : ℕ) : ℝ) = 2 * ((2^(2^(k+2)-1) : ℕ) : ℝ) := by exact_mod_cast h1
  rw [dropN]; push_cast at h2 ⊢; linarith

lemma M_ge (k : ℕ) : (16:ℝ) ≤ 2^(2^(k+2)) := by
  calc (16:ℝ) = 2^4 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (four_le (by omega))

lemma sep_bad (k : ℕ) : sep (peakN k) = 1 / 2^(2^(k+2)+2^(k+1)) := by
  have h : Block _ (peakN k) _ _ := Block.iv' (k+1) (by omega)
  have hlo : 2^(2^(k+1+1)+2^(k+1)) - 2^(2^(k+1+1)) + 1 ≤ peakN k := by
    have hW := pow_two_le (v := k+1) (by omega)
    have e1 : 2^(k+2) = 2^(k+1)+2^(k+1) := by ring
    have e2 : 2^(k+3) = 2^(k+2)+2^(k+2) := by ring
    have h1 : 2^(2^(k+2)+2^(k+1)) < 2^(2^(k+3)-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2^(2^(k+2)) < 2^(2^(k+2)+2^(k+1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    unfold peakN
    rw [show k+1+1 = k+2 from rfl]
    omega
  rw [sep_of (h.isLeast hlo le_rfl)]
  rw [show k+1+1 = k+2 from rfl]; ring

lemma sep_good (k : ℕ) : sep (dropN k) = 1 / 2^(2^(k+2)) / 2 := by
  have h2 : 2^(2^(k+2)-1) ≤ 2^(2^(k+2)+1) :=
    Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (Nat.le_succ _))
  have h3 : dropN k ≤ 2^(2^(k+2)+1) + 4 := by unfold dropN; omega
  exact sep_of ((Block.i (k+2) (by omega)).isLeast le_rfl h3)

lemma bad_val (k : ℕ) : (peakN k:ℝ)^3 * sep (peakN k)^4 = (1/2 - (2^(2^(k+2)))⁻¹)^3 := by
  have hM := M_ge k
  have e : (2:ℝ)^(2^(k+2)+2^(k+1)) ^ 1 = 2^(2^(k+2)+2^(k+1)) := by rw [pow_one]
  have e4 : ((2:ℝ)^(2^(k+2)+2^(k+1)))^4 = (2^(2^(k+2)))^6 := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [bad_cast, sep_bad, div_pow, one_pow, e4]
  generalize (2:ℝ)^(2^(k+2)) = M at *
  have : M ≠ 0 := by linarith
  field_simp

lemma good_val (k : ℕ) : (dropN k:ℝ) * sep (dropN k) = 1/4 + (2^(2^(k+2)))⁻¹ := by
  have hM := M_ge k
  rw [good_cast, sep_good]
  generalize (2:ℝ)^(2^(k+2)) = M at *
  have : M ≠ 0 := by linarith
  field_simp; ring

lemma bad_two (k : ℕ) : 2 ≤ peakN k := by
  have h := bad_cast k; have hM := M_ge k
  have : (2:ℝ) ≤ peakN k := by rw [h]; nlinarith
  exact_mod_cast this
lemma good_two (k : ℕ) : 2 ≤ dropN k := Nat.le_add_left _ _

lemma inv_tendsto : Tendsto (fun k : ℕ => ((2:ℝ)^(2^(k+2)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_M 2)

lemma tendsto_bad : Tendsto peakN atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_M 2)
  rw [bad_cast]; have := M_ge k; nlinarith
lemma tendsto_good : Tendsto dropN atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun k => ?_) ((tendsto_M 2).atTop_div_const (r := 2) (by norm_num))
  rw [good_cast]; linarith

lemma bad_limit : Tendsto (fun k => (peakN k:ℝ)^((3:ℝ)/4) * sep (peakN k)) atTop
    (𝓝 (2^(-(3:ℝ)/4))) := by
  have h1 : Tendsto (fun k : ℕ => (1/2 - ((2:ℝ)^(2^(k+2)))⁻¹)^3) atTop (𝓝 ((1/2 - 0)^3)) :=
    (tendsto_const_nhds.sub inv_tendsto).pow 3
  have h2 := h1.rpow_const (p := (1:ℝ)/4) (.inr (by norm_num))
  rw [show ((1:ℝ)/2 - 0)^3 = 1/8 by norm_num, const_eq] at h2
  refine h2.congr fun k => ?_
  rw [norm_eq (bad_two k), bad_val]

lemma good_limit : Tendsto (fun k => (dropN k:ℝ) * sep (dropN k)) atTop (𝓝 (1/4)) := by
  have := (tendsto_const_nhds (x := (1:ℝ)/4)).add inv_tendsto
  rw [add_zero] at this
  exact this.congr fun k => (good_val k).symm

/-- limsup from an eventual bound and a subsequence reaching it -/
lemma limsup_of {f : ℕ → ℝ} {c b : ℝ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h1 : ∀ᶠ n in atTop, f n ≤ c) (h0 : ∀ᶠ n in atTop, b ≤ f n)
    (h2 : Tendsto (f ∘ s) atTop (𝓝 c)) : limsup f atTop = c := by
  have hb : IsBoundedUnder (· ≤ ·) atTop f := ⟨c, eventually_map.mpr h1⟩
  have hcb : IsCoboundedUnder (· ≤ ·) atTop f :=
    (IsBoundedUnder.isCoboundedUnder_le ⟨b, eventually_map.mpr h0⟩)
  apply le_antisymm (limsup_le_of_le hcb h1)
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨a', h3, h4⟩ := exists_between ha
  refine h3.trans_le (le_limsup_of_frequently_le ?_ hb)
  exact hs.frequently ((h2.eventually (lt_mem_nhds h4)).mono fun _ h => h.le).frequently

lemma liminf_of {f : ℕ → ℝ} {c b : ℝ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h1 : ∀ᶠ n in atTop, c ≤ f n) (h0 : ∀ᶠ n in atTop, f n ≤ b)
    (h2 : Tendsto (f ∘ s) atTop (𝓝 c)) : liminf f atTop = c := by
  have hb : IsBoundedUnder (· ≥ ·) atTop f := ⟨c, eventually_map.mpr h1⟩
  have hcb : IsCoboundedUnder (· ≥ ·) atTop f :=
    (IsBoundedUnder.isCoboundedUnder_ge ⟨b, eventually_map.mpr h0⟩)
  apply le_antisymm _ (le_liminf_of_le hcb h1)
  refine le_of_forall_gt fun a ha => ?_
  obtain ⟨a', h3, h4⟩ := exists_between ha
  refine (liminf_le_of_frequently_le ?_ hb).trans_lt h4
  exact hs.frequently ((h2.eventually (gt_mem_nhds h3)).mono fun _ h => h.le).frequently

/-- **limsup of `N^{3/4} q(Q_N)` is exactly `2^{-3/4}`.** -/
theorem limsup_sep : limsup (fun N : ℕ => (N:ℝ)^((3:ℝ)/4) * sep N) atTop = 2^(-(3:ℝ)/4) := by
  refine limsup_of (b := 0) tendsto_bad ?_ ?_ bad_limit
  · filter_upwards [eventually_ge_atTop 2] with N hN using (sep_upper_rpow hN).le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have := sep_pos hN; positivity

/-- **liminf of `N^{3/4} q(Q_N)` is `0`.** -/
theorem liminf_sep : liminf (fun N : ℕ => (N:ℝ)^((3:ℝ)/4) * sep N) atTop = 0 := by
  refine liminf_of (b := 2^(-(3:ℝ)/4)) tendsto_good ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have := sep_pos hN; positivity
  · filter_upwards [eventually_ge_atTop 2] with N hN using (sep_upper_rpow hN).le
  · have h1 : Tendsto (fun k => ((dropN k:ℝ))^(-((1:ℝ)/4))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp tendsto_good)
    have h2 := h1.mul good_limit
    rw [zero_mul] at h2
    refine h2.congr fun k => ?_
    have hp : (0:ℝ) < dropN k := by exact_mod_cast (by have := good_two k; omega : 0 < dropN k)
    simp only [Function.comp]
    rw [← mul_assoc]; congr 1
    nth_rewrite 2 [← Real.rpow_one (dropN k:ℝ)]
    rw [← Real.rpow_add hp]; norm_num

/-- **liminf of `N q(Q_N)` is exactly `1/4`.** The product is not bounded above, so the
coboundedness that `liminf` needs comes from the subsequence `dropN`. -/
theorem liminf_sep_linear : liminf (fun N : ℕ => (N:ℝ) * sep N) atTop = 1/4 := by
  have h1 : ∀ᶠ N : ℕ in atTop, 1/4 ≤ (N:ℝ) * sep N := by
    filter_upwards [eventually_ge_atTop 2] with N hN using (sep_lower hN).le
  have hfreq : ∀ a : ℝ, 1/4 < a → ∃ᶠ N : ℕ in atTop, (N:ℝ) * sep N ≤ a := fun a ha =>
    tendsto_good.frequently
      ((good_limit.eventually (gt_mem_nhds ha)).mono fun _ h => h.le).frequently
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => (N:ℝ) * sep N) :=
    ⟨1/4, eventually_map.mpr h1⟩
  have hcb : IsCoboundedUnder (· ≥ ·) atTop (fun N : ℕ => (N:ℝ) * sep N) := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨N, h2, h3⟩ := ((hfreq 1 (by norm_num)).and_eventually (eventually_map.mp ha)).exists
    exact le_trans h3 h2
  apply le_antisymm _ (le_liminf_of_le hcb h1)
  exact le_of_forall_gt_imp_ge_of_dense fun a ha => liminf_le_of_frequently_le (hfreq a ha) hb

/-- decay exponent -/
noncomputable def expo (N : ℕ) : ℝ := -Real.log (sep N) / Real.log N

lemma expo_lower {N : ℕ} (hN : 2 ≤ N) : 3/4 ≤ expo N := by
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  have hs := sep_pos hN
  have h := Real.log_le_log (by positivity) (sep_upper hN).le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have h8 : Real.log (1/8) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  rw [expo, le_div_iff₀ (Real.log_pos hp)]
  push_cast at h; linarith

lemma expo_upper {N : ℕ} (hN : 2 ≤ N) : expo N ≤ 1 + Real.log 4 / Real.log N := by
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  have hs := sep_pos hN
  have hl := Real.log_pos hp
  have h := Real.log_le_log (by norm_num) (sep_lower hN).le
  rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv] at h
  rw [expo, div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']; linarith

lemma log_tendsto (c : ℝ) : Tendsto (fun N : ℕ => c / Real.log N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **The decay exponent `-log q / log N` has liminf `3/4`.** -/
theorem liminf_expo : liminf expo atTop = 3/4 := by
  refine liminf_of (b := 2) tendsto_bad ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN using expo_lower hN
  · filter_upwards [eventually_ge_atTop 2,
      (log_tendsto (Real.log 4)).eventually (gt_mem_nhds one_pos)] with N hN h
    linarith [expo_upper hN]
  · have h1 := ((log_tendsto (Real.log 64 / 4)).comp tendsto_bad).const_add (3/4)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun k => expo_lower (bad_two k)) fun k => ?_
    have hN := bad_two k
    have hp : (1:ℝ) < peakN k := by exact_mod_cast hN
    have hs := sep_pos hN
    have hl := Real.log_pos hp
    have hv : (1:ℝ)/64 ≤ (peakN k:ℝ)^3 * sep (peakN k)^4 := by
      rw [bad_val]
      have h3 : ((2:ℝ)^(2^(k+2)))⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) (M_ge k)
      calc (1:ℝ)/64 = (1/4)^3 := by norm_num
        _ ≤ _ := by gcongr; linarith
    have h := Real.log_le_log (by norm_num) hv
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
      Real.log_inv] at h
    simp only [Function.comp]
    rw [expo, div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    push_cast at h; linarith

/-- **The decay exponent `-log q / log N` has limsup `1`.** -/
theorem limsup_expo : limsup expo atTop = 1 := by
  have key : ∀ c : ℝ, 1 < c → ∀ᶠ N : ℕ in atTop, expo N ≤ c := by
    intro c hc
    filter_upwards [eventually_ge_atTop 2,
      (log_tendsto (Real.log 4)).eventually (gt_mem_nhds (sub_pos.mpr hc))] with N hN h
    linarith [expo_upper hN]
  have hlow : ∀ᶠ N : ℕ in atTop, 3/4 ≤ expo N := by
    filter_upwards [eventually_ge_atTop 2] with N hN using expo_lower hN
  have hcb : IsCoboundedUnder (· ≤ ·) atTop expo :=
    IsBoundedUnder.isCoboundedUnder_le ⟨3/4, eventually_map.mpr hlow⟩
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun c hc => limsup_le_of_le hcb (key c hc)
  · refine le_limsup_of_frequently_le ?_ ⟨2, eventually_map.mpr (key 2 (by norm_num))⟩
    refine tendsto_good.frequently (Eventually.of_forall fun k => ?_).frequently
    have hN := good_two k
    have hp : (1:ℝ) < dropN k := by exact_mod_cast hN
    have hs := sep_pos hN
    have hv : (dropN k:ℝ) * sep (dropN k) ≤ 1 := by
      rw [good_val]
      have h3 : ((2:ℝ)^(2^(k+2)))⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) (M_ge k)
      linarith
    have h := Real.log_le_log (by positivity) hv
    rw [Real.log_mul (by positivity) (by positivity), Real.log_one] at h
    rw [expo, le_div_iff₀ (Real.log_pos hp)]; linarith

end SobolSep
