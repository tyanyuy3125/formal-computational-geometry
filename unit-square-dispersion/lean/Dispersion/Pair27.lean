/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! The inequality for one pair of neighbours: two real variables, sharp at the golden box. -/

open Real Set

namespace Dispersion

/-- A function with `f'' ≤ 0` between `c` and `x` and `f' c = 0` has `f x ≤ f c`. -/
lemma crit_concave27 {f f' f'' : ℝ → ℝ} {c x : ℝ}
    (h1 : ∀ t ∈ uIcc c x, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ uIcc c x, HasDerivAt f' (f'' t) t)
    (h3 : ∀ t ∈ uIcc c x, f'' t ≤ 0) (h0 : f' c = 0) : f x ≤ f c := by
  rcases lt_trichotomy c x with h | h | h
  · rw [uIcc_of_le h.le] at h1 h2 h3
    obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) (fun t ht => h1 t (Ioo_subset_Icc_self ht))
    obtain ⟨η, hη, e2⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1
      (fun t ht => (h2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt)
      (fun t ht => h2 t ⟨ht.1.le, (ht.2.trans hξ.2).le⟩)
    have h4 := h3 η ⟨hη.1.le, (hη.2.trans hξ.2).le⟩
    have p1 : 0 < x - c := by linarith
    have p2 : 0 < ξ - c := by linarith [hξ.1]
    rw [eq_div_iff p1.ne'] at e1
    rw [eq_div_iff p2.ne'] at e2
    have h5 : f' ξ ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 h4) p2.le]
    nlinarith [mul_nonneg (neg_nonneg.2 h5) p1.le]
  · rw [h]
  · rw [uIcc_of_ge h.le] at h1 h2 h3
    obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) (fun t ht => h1 t (Ioo_subset_Icc_self ht))
    obtain ⟨η, hη, e2⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.2
      (fun t ht => (h2 t ⟨hξ.1.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => h2 t ⟨(hξ.1.trans ht.1).le, ht.2.le⟩)
    have h4 := h3 η ⟨(hξ.1.trans hη.1).le, hη.2.le⟩
    have p1 : 0 < c - x := by linarith
    have p2 : 0 < c - ξ := by linarith [hξ.2]
    rw [eq_div_iff p1.ne'] at e1
    rw [eq_div_iff p2.ne'] at e2
    have h5 : 0 ≤ f' ξ := by nlinarith [mul_nonneg (neg_nonneg.2 h4) p2.le]
    nlinarith [mul_nonneg h5 p1.le]

/-- A function with `f'' ≥ 0` on `[u,v]` is at most the larger end value. -/
lemma convex_ends27 {f f' f'' : ℝ → ℝ} {u v x : ℝ} (hx : x ∈ Icc u v)
    (h1 : ∀ t ∈ Icc u v, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc u v, HasDerivAt f' (f'' t) t)
    (h3 : ∀ t ∈ Icc u v, 0 ≤ f'' t) (hu : f u ≤ 0) (hv : f v ≤ 0) : f x ≤ 0 := by
  have hc : ConvexOn ℝ (Icc u v) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v) (f' := f') (f'' := f'')
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · exact fun t ht => (h1 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (h2 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => h3 t (interior_subset ht)
  have huv : u ≤ v := hx.1.trans hx.2
  exact (hc.le_max_of_mem_Icc (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) hx).trans (max_le hu hv)

/-- `S = 5 - 2√5 = √5/φ³`, the reciprocal of the golden constant. -/
noncomputable def S27 : ℝ := 5 - 2 * √5
noncomputable def al27 : ℝ := (12 * Real.log goldenRatio - 2 * √5) / (5 + √5)
noncomputable def be27 : ℝ := (S27 - al27) / 3

lemma sqrt5_bd27 : (2.236 : ℝ) < √5 ∧ √5 < 2.2361 ∧ √5 * √5 = 5 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩

lemma ell_bd27 : (0.4 : ℝ) < Real.log goldenRatio ∧ Real.log goldenRatio < 0.5 := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  have hp : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have hφ : (goldenRatio : ℝ) = (1 + √5) / 2 := rfl
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  constructor
  · have h : (2 : ℝ) < Real.log (goldenRatio ^ 5) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have h5 : (goldenRatio : ℝ) ^ 5 = 5 * goldenRatio + 3 := by
        have h2 := goldenRatio_sq
        calc (goldenRatio : ℝ) ^ 5 = goldenRatio ^ 2 * goldenRatio ^ 2 * goldenRatio := by ring
          _ = (goldenRatio + 1) * (goldenRatio + 1) * goldenRatio := by rw [h2]
          _ = goldenRatio ^ 2 * goldenRatio + 2 * goldenRatio ^ 2 + goldenRatio := by ring
          _ = (goldenRatio + 1) * goldenRatio + 2 * (goldenRatio + 1) + goldenRatio := by rw [h2]
          _ = goldenRatio ^ 2 + 4 * goldenRatio + 2 := by ring
          _ = 5 * goldenRatio + 3 := by rw [h2]; ring
      rw [h5, hφ]
      have := Real.exp_pos 1
      nlinarith
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  · have h : Real.log (goldenRatio ^ 2) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by positivity), goldenRatio_sq, hφ]
      linarith
    rw [Real.log_pow] at h
    push_cast at h
    linarith

lemma const_bd27 : 0.04 < al27 ∧ al27 < 0.22 ∧ 0.1 < be27 ∧ be27 < 0.17 ∧ al27 + 3 * be27 = S27 := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  obtain ⟨l1, l2⟩ := ell_bd27
  have a1 : 0.04 < al27 := by unfold al27; rw [lt_div_iff₀ (by linarith)]; linarith
  have a2 : al27 < 0.22 := by unfold al27; rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨a1, a2, ?_, ?_, ?_⟩ <;> unfold be27 S27 <;> linarith

lemma log_gold27 : Real.log (√5 - 2) = -3 * Real.log goldenRatio ∧
    Real.log ((1 + (√5 - 2)) / 2) = -Real.log goldenRatio := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  have hφ : (goldenRatio : ℝ) = (1 + √5) / 2 := rfl
  have hp : (0 : ℝ) < goldenRatio := goldenRatio_pos
  constructor
  · have : √5 - 2 = (goldenRatio ^ 3)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hφ]
      have : ((1 + √5) / 2) ^ 3 = 2 + √5 := by
        have : ((1 + √5) / 2) ^ 3 = (1 + 3 * √5 + 3 * (√5 * √5) + (√5 * √5) * √5) / 8 := by ring
        rw [this, w3]; ring
      rw [this]; nlinarith
    rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
  · have : (1 + (√5 - 2)) / 2 = goldenRatio⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hφ]; nlinarith
    rw [this, Real.log_inv]

/-- The symmetric case: both inner points at the same distance. -/
lemma sym_ineq27 {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    -(2 * ((1 + r) / 2 + al27) * Real.log ((1 + r) / 2)) + (r + (al27 + be27)) * Real.log r ≤ 0 := by
  obtain ⟨w1, w2, w3⟩ := sqrt5_bd27
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  obtain ⟨lg1, lg2⟩ := log_gold27
  set k := al27 + be27 with hk
  let f : ℝ → ℝ := fun r => -(2 * ((1 + r) / 2 + al27) * Real.log ((1 + r) / 2)) + (r + k) * Real.log r
  let f' : ℝ → ℝ := fun r => Real.log r - Real.log ((1 + r) / 2) - al27 / ((1 + r) / 2) + k / r
  let f'' : ℝ → ℝ := fun r => (r * (1 + r) + 2 * al27 * r ^ 2 - k * (1 + r) ^ 2) / (r ^ 2 * (1 + r) ^ 2)
  have d0 : ∀ t : ℝ, 0 < t → HasDerivAt (fun r : ℝ => (1 + r) / 2) (1 / 2) t := fun t _ =>
    ((hasDerivAt_id t).const_add 1).div_const 2
  have d1 : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have hm : (1 + t) / 2 ≠ 0 := by positivity
    have e1 := ((((d0 t ht).add_const al27).const_mul 2).mul ((d0 t ht).log hm)).neg
    have e2 := ((hasDerivAt_id t).add_const k).mul (Real.hasDerivAt_log ht.ne')
    refine HasDerivAt.congr_deriv (f := f) (e1.add e2) ?_
    simp only [f', id]
    field_simp
    ring
  have d2 : ∀ t : ℝ, 0 < t → HasDerivAt f' (f'' t) t := by
    intro t ht
    have hm : (1 + t) / 2 ≠ 0 := by positivity
    have e1 := (Real.hasDerivAt_log ht.ne').sub ((d0 t ht).log hm)
    have e2 := e1.sub ((hasDerivAt_const t al27).div (d0 t ht) hm)
    have e3 := e2.add ((hasDerivAt_const t k).div (hasDerivAt_id t) ht.ne')
    refine HasDerivAt.congr_deriv (f := f') e3 ?_
    have : (1 + t) ≠ 0 := by positivity
    simp only [f'', id]
    field_simp
    ring
  let N : ℝ → ℝ := fun r => r * (1 + r) + 2 * al27 * r ^ 2 - k * (1 + r) ^ 2
  have Nmono : ∀ s t : ℝ, 0 < s → s ≤ t → N s ≤ N t := by
    intro s t hs hst
    have : N t - N s = (t - s) * ((1 + 2 * al27 - k) * (t + s) + (1 - 2 * k)) := by simp only [N]; ring
    have h2 : 0 ≤ (1 + 2 * al27 - k) * (t + s) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg (sub_nonneg.2 hst) (by linarith : 0 ≤ (1 + 2 * al27 - k) * (t + s) + (1 - 2 * k))
    linarith
  have hrs : 0 < √5 - 2 := by linarith
  have fgold : f (√5 - 2) = 0 := by
    simp only [f]
    rw [lg1, lg2]
    have : S27 = 5 - 2 * √5 := rfl
    have hbe : k = (S27 + 2 * al27) / 3 := by rw [hk]; linarith
    rw [hbe, this]; ring
  have f'gold : f' (√5 - 2) = 0 := by
    simp only [f']
    rw [lg1, lg2]
    have : S27 = 5 - 2 * √5 := rfl
    have hbe : k = (S27 + 2 * al27) / 3 := by rw [hk]; linarith
    have i1 : al27 / ((1 + (√5 - 2)) / 2) = al27 * ((1 + √5) / 2) := by
      rw [div_eq_iff (by linarith)]; linear_combination (-(al27 / 4)) * w3
    have i2 : k / (√5 - 2) = k * (√5 + 2) := by
      rw [div_eq_iff hrs.ne']; linear_combination (-k) * w3
    have i3 : al27 * (5 + √5) = 12 * Real.log goldenRatio - 2 * √5 := by
      unfold al27; exact div_mul_cancel₀ _ (by linarith)
    rw [i1, i2, hbe, this]
    linear_combination (1 / 6) * i3 - (2 / 3) * w3
  have Ngold : N (√5 - 2) ≤ 0 := by
    have hbe : k = (S27 + 2 * al27) / 3 := by rw [hk]; linarith
    have : S27 = 5 - 2 * √5 := rfl
    have e : N (√5 - 2) = (5 - √5 * 1 - 2 * √5 + 2) + 2 * al27 * (9 - 4 * √5) - k * (6 - 2 * √5) := by
      simp only [N]; linear_combination (1 + 2 * al27 - k) * w3
    rw [e, hbe, this]
    nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 w1), mul_pos (sub_pos.2 a1) (sub_pos.2 w2)]
  have sg : ∀ t : ℝ, 0 < t → N t ≤ 0 → f'' t ≤ 0 := fun t ht h => div_nonpos_of_nonpos_of_nonneg h (by positivity)
  have sg' : ∀ t : ℝ, 0 < t → 0 ≤ N t → 0 ≤ f'' t := fun t ht h => div_nonneg h (by positivity)
  have case1 : ∀ x : ℝ, 0 < x → N x ≤ 0 → f x ≤ 0 := by
    intro x hx hN
    rw [← fgold]
    have hpos : ∀ t ∈ uIcc (√5 - 2) x, 0 < t := fun t ht => lt_of_lt_of_le (lt_min hrs hx) ht.1
    refine crit_concave27 (f' := f') (f'' := f'') (fun t ht => d1 t (hpos t ht)) (fun t ht => d2 t (hpos t ht)) ?_ f'gold
    intro t ht
    refine sg t (hpos t ht) ?_
    rcases le_total (√5 - 2) x with h | h
    · rw [uIcc_of_le h] at ht; exact (Nmono t x (hrs.trans_le ht.1) ht.2).trans hN
    · rw [uIcc_of_ge h] at ht; exact (Nmono t _ (hx.trans_le ht.1) ht.2).trans Ngold
  change f r ≤ 0
  rcases le_total (N r) 0 with hN | hN
  · exact case1 r h0 hN
  · have hr : √5 - 2 ≤ r := by
      by_contra hcon
      push Not at hcon
      have h2 : N (√5 - 2) - N r = ((√5 - 2) - r) * ((1 + 2 * al27 - k) * ((√5 - 2) + r) + (1 - 2 * k)) := by
        simp only [N]; ring
      have h3 : 0 ≤ (1 + 2 * al27 - k) * ((√5 - 2) + r) := mul_nonneg (by linarith) (by linarith)
      have := mul_pos (sub_pos.2 hcon) (by linarith : 0 < (1 + 2 * al27 - k) * ((√5 - 2) + r) + (1 - 2 * k))
      linarith
    have hNc : ContinuousOn N (Icc (√5 - 2) r) := by
      apply Continuous.continuousOn; simp only [N]; fun_prop
    obtain ⟨r0, hr0, e0⟩ := intermediate_value_Icc hr hNc ⟨Ngold, hN⟩
    have r0p : 0 < r0 := hrs.trans_le hr0.1
    refine convex_ends27 (f := f) (f' := f') (f'' := f'') (u := r0) (v := 1) ⟨hr0.2, h1⟩
      (fun t ht => d1 t (r0p.trans_le ht.1)) (fun t ht => d2 t (r0p.trans_le ht.1)) ?_ (case1 r0 r0p e0.le) ?_
    · intro t ht
      exact sg' t (r0p.trans_le ht.1) (e0 ▸ Nmono r0 t r0p ht.1)
    · simp [f]

/-- The general case, `p ≤ q`. -/
lemma two_ineq27' {r p q : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (hrp : r ≤ p) (hpq : p ≤ q) (hs : p + q = 1 + r) :
    -((p + al27) * Real.log p) - (q + al27) * Real.log q + (r + (al27 + be27)) * Real.log r ≤ 0 := by
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  have hq : q = 1 + r - p := by linarith
  subst hq
  set c := (r + (al27 + be27)) * Real.log r with hc
  let m := (1 + r) / 2
  let f : ℝ → ℝ := fun p => -((p + al27) * Real.log p) - (1 + r - p + al27) * Real.log (1 + r - p) + c
  let f' : ℝ → ℝ := fun p => Real.log (1 + r - p) - Real.log p - al27 / p + al27 / (1 + r - p)
  let Q : ℝ → ℝ := fun p => (1 + r) * (p * (1 + r - p)) - al27 * (1 + r) ^ 2 + 2 * al27 * (p * (1 + r - p))
  let f'' : ℝ → ℝ := fun p => -Q p / (p ^ 2 * (1 + r - p) ^ 2)
  have hpm : p ≤ m := by simp only [m]; linarith
  have d1 : ∀ t : ℝ, 0 < t → t ≤ m → HasDerivAt f (f' t) t := by
    intro t ht htm
    have hq : 0 < 1 + r - t := by simp only [m] at htm; linarith
    have e0 : HasDerivAt (fun p : ℝ => 1 + r - p) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 + r)
    have e1 := (((hasDerivAt_id t).add_const al27).mul (Real.hasDerivAt_log ht.ne')).neg
    have e2 := (e0.add_const al27).mul (e0.log hq.ne')
    refine HasDerivAt.congr_deriv (f := f) ((e1.sub e2).add_const c) ?_
    simp only [f', id]
    field_simp
    ring
  have d2 : ∀ t : ℝ, 0 < t → t ≤ m → HasDerivAt f' (f'' t) t := by
    intro t ht htm
    have hq : 0 < 1 + r - t := by simp only [m] at htm; linarith
    have e0 : HasDerivAt (fun p : ℝ => 1 + r - p) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 + r)
    have e1 := ((e0.log hq.ne').sub (Real.hasDerivAt_log ht.ne')).sub ((hasDerivAt_const t al27).div (hasDerivAt_id t) ht.ne')
    have e2 := e1.add ((hasDerivAt_const t al27).div e0 hq.ne')
    refine HasDerivAt.congr_deriv (f := f') e2 ?_
    simp only [f'', Q, id]
    have h2 := hq.ne'
    field_simp
    ring
  have Qmono : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ m → Q s ≤ Q t := by
    intro s t hs hst htm
    simp only [m] at htm
    have : Q t - Q s = (1 + r + 2 * al27) * ((t - s) * (1 + r - t - s)) := by simp only [Q]; ring
    have h2 := mul_nonneg (by linarith : 0 ≤ 1 + r + 2 * al27)
      (mul_nonneg (sub_nonneg.2 hst) (by linarith : 0 ≤ 1 + r - t - s))
    linarith
  have hmp : 0 < m := by simp only [m]; linarith
  have Qm : 0 ≤ Q m := by
    have : Q m = (1 + r) ^ 2 * ((1 + r) / 4 - al27 / 2) := by simp only [Q, m]; ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have fm : f m ≤ 0 := by
    have h := sym_ineq27 h0 h1
    have e : 1 + r - m = m := by simp only [m]; ring
    simp only [f, e, hc]
    simp only [m]
    linarith
  have f'm : f' m = 0 := by
    have e : 1 + r - m = m := by simp only [m]; ring
    simp only [f', e]; ring
  have case1 : ∀ x : ℝ, 0 < x → x ≤ m → 0 ≤ Q x → f x ≤ 0 := by
    intro x hx hxm hQ
    refine le_trans ?_ fm
    refine crit_concave27 (f' := f') (f'' := f'') ?_ ?_ ?_ f'm
    all_goals
      intro t ht
      rw [uIcc_of_ge hxm] at ht
    · exact d1 t (hx.trans_le ht.1) ht.2
    · exact d2 t (hx.trans_le ht.1) ht.2
    · have := Qmono x t hx ht.1 ht.2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hp : 0 < p := h0.trans_le hrp
  change f p ≤ 0
  rcases le_total 0 (Q p) with hQ | hQ
  · exact case1 p hp hpm hQ
  · have hQc : ContinuousOn Q (Icc p m) := by
      apply Continuous.continuousOn; simp only [Q]; fun_prop
    obtain ⟨p1, hp1, e1⟩ := intermediate_value_Icc hpm hQc ⟨hQ, Qm⟩
    refine convex_ends27 (f := f) (f' := f') (f'' := f'') (u := r) (v := p1) ⟨hrp, hp1.1⟩
      (fun t ht => d1 t (h0.trans_le ht.1) (ht.2.trans hp1.2)) (fun t ht => d2 t (h0.trans_le ht.1) (ht.2.trans hp1.2))
      ?_ ?_ (case1 p1 (hp.trans_le hp1.1) hp1.2 e1.ge)
    · intro t ht
      have := Qmono t p1 (h0.trans_le ht.1) ht.2 hp1.2
      exact div_nonneg (by linarith) (by positivity)
    · have e : 1 + r - r = 1 := by ring
      simp only [f, hc, e, Real.log_one, mul_zero, sub_zero]
      have := Real.log_nonpos h0.le h1
      nlinarith

/-- **The pair inequality**, `p + q = 1 + r`, `0 < r ≤ p, q`; equality at `p = q = 1/φ`, `r = 1/φ³`. -/
theorem two_ineq27 {r p q : ℝ} (h0 : 0 < r) (hrp : r ≤ p) (hrq : r ≤ q) (hs : p + q = 1 + r) :
    r * Real.log r - p * Real.log p - q * Real.log q - al27 * (Real.log p + Real.log q - Real.log r)
      + be27 * Real.log r ≤ 0 := by
  have h1 : r ≤ 1 := by linarith
  rcases le_total p q with h | h
  · have := two_ineq27' h0 h1 hrp h hs
    linarith
  · have := two_ineq27' h0 h1 hrq h (by linarith)
    linarith

end Dispersion
