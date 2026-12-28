/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Pair27

/-! The pair inequality integrated over the strip heights `s` with weight `ds/s`. -/

open Real Set MeasureTheory intervalIntegral

namespace Dispersion

lemma cont_pos27 {a b c : ℝ} (ha : 0 < a) (n : ℕ) :
    ContinuousOn (fun s : ℝ => max 0 (s - c) / s ^ n) (Icc a b) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => ?_)
  have : 0 < s := ha.trans_le hs.1
  positivity

lemma int_pos27 {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    IntervalIntegrable (fun s : ℝ => max 0 (s - c) / s ^ n) volume a b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact cont_pos27 ha n)

lemma zero_part27 {v c : ℝ} (hvc : v ≤ c) (n : ℕ) : ∫ s in v..c, max 0 (s - c) / s ^ n = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_le hvc] at hs
    simp [max_eq_left (sub_nonpos.2 hs.2)]

lemma int_one27 {v c H : ℝ} (hv : 0 < v) (hvc : v ≤ c) (hcH : c ≤ H) :
    ∫ s in v..H, max 0 (s - c) / s ^ 1 = (H - c) - c * (Real.log H - Real.log c) := by
  have hc := hv.trans_le hvc
  rw [← integral_add_adjacent_intervals (int_pos27 hv hvc 1) (int_pos27 hc hcH 1), zero_part27 hvc, zero_add]
  have h : ∀ s ∈ uIcc c H, HasDerivAt (fun s : ℝ => s - c * Real.log s) (max 0 (s - c) / s ^ 1) s := by
    intro s hs
    rw [uIcc_of_le hcH] at hs
    have h0 : 0 < s := hc.trans_le hs.1
    refine ((hasDerivAt_id s).sub ((Real.hasDerivAt_log h0.ne').const_mul c)).congr_deriv ?_
    rw [max_eq_right (sub_nonneg.2 hs.1)]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt h (int_pos27 hc hcH 1)]
  ring

lemma int_two27 {v c H : ℝ} (hv : 0 < v) (hvc : v ≤ c) (hcH : c ≤ H) :
    ∫ s in v..H, max 0 (s - c) / s ^ 2 = Real.log H - Real.log c + c / H - 1 := by
  have hc := hv.trans_le hvc
  rw [← integral_add_adjacent_intervals (int_pos27 hv hvc 2) (int_pos27 hc hcH 2), zero_part27 hvc, zero_add]
  have h : ∀ s ∈ uIcc c H, HasDerivAt (fun s : ℝ => Real.log s + c / s) (max 0 (s - c) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hcH] at hs
    have h0 : 0 < s := hc.trans_le hs.1
    refine ((Real.hasDerivAt_log h0.ne').add ((hasDerivAt_const s c).div (hasDerivAt_id s) h0.ne')).congr_deriv ?_
    rw [max_eq_right (sub_nonneg.2 hs.1)]
    simp only [id]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt h (int_pos27 hc hcH 2), div_self hc.ne']
  ring

/-- Length of the set of strip positions at which the pair is a pair of neighbours. -/
noncomputable def trap27 (v D U s : ℝ) : ℝ := max 0 (min (min D (s - v)) (min U (v + D + U - s)))

lemma trap_eq27 {v D U s : ℝ} (hD : 0 < D) (hU : 0 < U) (h1 : v ≤ s) (h2 : s ≤ v + D + U) :
    trap27 v D U s = max 0 (s - v) - max 0 (s - (v + D)) - max 0 (s - (v + U)) := by
  unfold trap27
  rcases max_cases 0 (s - v) with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;> rcases max_cases 0 (s - (v + D)) with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;>
    rcases max_cases 0 (s - (v + U)) with ⟨e3, g3⟩ | ⟨e3, g3⟩ <;> rw [e1, e2, e3] <;>
    rcases min_cases D (s - v) with ⟨e4, g4⟩ | ⟨e4, g4⟩ <;> rcases min_cases U (v + D + U - s) with ⟨e5, g5⟩ | ⟨e5, g5⟩ <;>
    rw [e4, e5] <;>
    [skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip;
     skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip; skip] <;>
    first
      | (rw [max_eq_right (le_min (by linarith) (by linarith))]
         first
           | (rw [min_eq_left (by linarith)]; linarith)
           | (rw [min_eq_right (by linarith)]; linarith))
      | (exfalso; linarith)

lemma trap_zero27 {v D U s : ℝ} (h : s ≤ v ∨ v + D + U ≤ s) : trap27 v D U s = 0 := by
  unfold trap27
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

lemma trap_nonneg27 (v D U s : ℝ) : 0 ≤ trap27 v D U s := le_max_left _ _

lemma trap_le27 {v D U s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) : trap27 v D U s ≤ s :=
  max_le hs ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))

/-- `1` if `v < s < H`, else `0`. -/
noncomputable def chi27 (v H s : ℝ) : ℝ := (Ioo v H).indicator (fun _ => 1) s

lemma chi_nonneg27 (v H s : ℝ) : 0 ≤ chi27 v H s := indicator_nonneg (fun _ _ => zero_le_one) _

/-- The integrand of a pair. -/
noncomputable def ker27 (v D U s : ℝ) : ℝ :=
  trap27 v D U s / ((v + D + U) * s) - al27 * (trap27 v D U s / s ^ 2) - be27 * (chi27 v (v + D + U) s / s)

lemma ker_int27 {a b : ℝ} (v D U : ℝ) (ha : 0 < a) (hab : a ≤ b) (hH : 0 < v + D + U) :
    IntervalIntegrable (ker27 v D U) volume a b := by
  have hT : ContinuousOn (trap27 v D U) (Icc a b) := by unfold trap27; fun_prop
  have hp : ∀ s ∈ Icc a b, 0 < s := fun s hs => ha.trans_le hs.1
  have i1 : IntervalIntegrable (fun s => trap27 v D U s / ((v + D + U) * s)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hT.div (by fun_prop) (fun s hs => (mul_pos hH (hp s hs)).ne')
  have i2 : IntervalIntegrable (fun s => al27 * (trap27 v D U s / s ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (hT.div (by fun_prop) (fun s hs => (pow_pos (hp s hs) 2).ne'))
  have i3 : IntervalIntegrable (fun s => be27 * (chi27 v (v + D + U) s / s)) volume a b := by
    refine IntervalIntegrable.const_mul ?_ _
    have e : (fun s => chi27 v (v + D + U) s / s) = (Ioo v (v + D + U)).indicator (fun s => s⁻¹) := by
      funext s
      unfold chi27
      by_cases h : s ∈ Ioo v (v + D + U) <;> simp [h]
    rw [e, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc a b) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_id.inv₀ (fun s hs => (hp s hs).ne')
    exact this.indicator measurableSet_Ioo
  exact (i1.sub i2).sub i3

/-- **Full range:** the integral of the kernel of a pair over all its strip heights is `≤ 0`. -/
theorem ker_full27 {v D U : ℝ} (hv : 0 < v) (hD : 0 < D) (hU : 0 < U) :
    ∫ s in v..(v + D + U), ker27 v D U s ≤ 0 := by
  set H := v + D + U with hH
  have hH0 : 0 < H := by positivity
  have hvH : v ≤ H := by linarith
  let g : ℝ → ℝ := fun s =>
    (H⁻¹ * (max 0 (s - v) / s ^ 1) - H⁻¹ * (max 0 (s - (v + D)) / s ^ 1) - H⁻¹ * (max 0 (s - (v + U)) / s ^ 1))
    - (al27 * (max 0 (s - v) / s ^ 2) - al27 * (max 0 (s - (v + D)) / s ^ 2) - al27 * (max 0 (s - (v + U)) / s ^ 2))
    - be27 * s⁻¹
  have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume v H := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hvH]
    exact continuousOn_id.inv₀ (fun s hs => (hv.trans_le hs.1).ne')
  have e : ∫ s in v..H, ker27 v D U s = ∫ s in v..H, g s := by
    rw [intervalIntegral.integral_of_le hvH, intervalIntegral.integral_of_le hvH,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
    have h0 : 0 < s := hv.trans hs.1
    simp only [ker27, g]
    rw [trap_eq27 hD hU hs.1.le hs.2.le, ← hH]
    have : chi27 v H s = 1 := by unfold chi27; simp [hs.1, hs.2]
    rw [this]
    field_simp
  have I1 := fun c : ℝ => (int_pos27 (c := c) hv hvH 1).const_mul H⁻¹
  have I2 := fun c : ℝ => (int_pos27 (c := c) hv hvH 2).const_mul al27
  rw [e]
  simp only [g]
  rw [intervalIntegral.integral_sub ((((I1 v).sub (I1 _)).sub (I1 _)).sub (((I2 v).sub (I2 _)).sub (I2 _))) (hinv.const_mul _),
    intervalIntegral.integral_sub (((I1 v).sub (I1 _)).sub (I1 _)) (((I2 v).sub (I2 _)).sub (I2 _)),
    intervalIntegral.integral_sub ((I1 v).sub (I1 _)) (I1 _), intervalIntegral.integral_sub (I1 v) (I1 _),
    intervalIntegral.integral_sub ((I2 v).sub (I2 _)) (I2 _), intervalIntegral.integral_sub (I2 v) (I2 _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_one27 hv le_rfl hvH, int_one27 hv (by linarith) (by linarith), int_one27 hv (by linarith) (by linarith),
    int_two27 hv le_rfl hvH, int_two27 hv (by linarith) (by linarith), int_two27 hv (by linarith) (by linarith),
    integral_inv_of_pos hv hH0, Real.log_div hH0.ne' hv.ne']
  have key := two_ineq27 (r := v / H) (p := (v + D) / H) (q := (v + U) / H) (by positivity)
    (by gcongr; linarith) (by gcongr; linarith) (by rw [hH] at hH0 ⊢; field_simp; ring)
  rw [Real.log_div hv.ne' hH0.ne', Real.log_div (by positivity) hH0.ne', Real.log_div (by positivity) hH0.ne'] at key
  refine le_of_eq_of_le ?_ key
  have hD' : D = H - v - U := by linarith
  field_simp
  rw [hD']
  ring

/-- **Any range:** a cut pair costs at most `1` per cut. -/
theorem ker_cut27 {v D U a b : ℝ} (hv : 0 < v) (hD : 0 < D) (hU : 0 < U) (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, ker27 v D U s ≤ chi27 v (v + D + U) a + chi27 v (v + D + U) b := by
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  set H := v + D + U with hH
  have hH0 : 0 < H := by positivity
  have n1 := chi_nonneg27 v H a
  have n2 := chi_nonneg27 v H b
  have kz : ∀ s, s ≤ v ∨ H ≤ s → ker27 v D U s = 0 := by
    intro s hs
    have : chi27 v H s = 0 := by
      unfold chi27
      refine indicator_of_notMem (fun h => ?_) _
      rcases hs with h' | h'
      · exact absurd h.1 (not_lt.2 h')
      · exact absurd h.2 (not_lt.2 h')
    simp only [ker27]
    rw [trap_zero27 hs, ← hH, this]; simp
  have z : ∀ x y : ℝ, x ≤ y → (y ≤ v ∨ H ≤ x) → ∫ s in x..y, ker27 v D U s = 0 := by
    intro x y hxy h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le hxy] at hs
      exact kz s (h.imp (fun h => hs.2.trans h) (fun h => h.trans hs.1))
  have bd : ∀ s, 0 < s → ker27 v D U s ≤ (Ioc v H).indicator (fun _ => H⁻¹) s := by
    intro s hs
    by_cases h : s ∈ Ioc v H
    · rw [indicator_of_mem h]
      have t0 := trap_nonneg27 v D U s
      have t1 := trap_le27 (D := D) (U := U) hv hs.le
      have c0 := chi_nonneg27 v H s
      have : trap27 v D U s / (H * s) ≤ H⁻¹ := by
        rw [div_le_iff₀ (by positivity)]; field_simp; exact t1
      have p1 : 0 ≤ al27 * (trap27 v D U s / s ^ 2) := by have := a1; positivity
      have p2 : 0 ≤ be27 * (chi27 v H s / s) := by have := b1; positivity
      simp only [ker27]
      rw [← hH]
      linarith
    · rw [indicator_of_notMem h, kz s ?_]
      by_contra hcon
      push Not at hcon
      exact h ⟨hcon.1, hcon.2.le⟩
  have one : ∫ s in a..b, ker27 v D U s ≤ 1 := by
    have i0 : IntegrableOn ((Ioc v H).indicator (fun _ => H⁻¹)) (Ioc a b) :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioc
    calc ∫ s in a..b, ker27 v D U s ≤ ∫ s in a..b, (Ioc v H).indicator (fun _ => H⁻¹) s :=
          intervalIntegral.integral_mono_on hab (ker_int27 v D U ha hab hH0)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 i0) (fun s hs => bd s (ha.trans_le hs.1))
      _ ≤ 1 := by
          rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
          have h1 : volume.real (Ioc a b ∩ Ioc v H) ≤ volume.real (Ioc v H) :=
            measureReal_mono inter_subset_right (by simp)
          rw [Real.volume_real_Ioc_of_le (by linarith : v ≤ H)] at h1
          have : volume.real (Ioc a b ∩ Ioc v H) * H⁻¹ ≤ H * H⁻¹ := by gcongr; linarith
          rwa [mul_inv_cancel₀ hH0.ne'] at this
  have ca : v < a → a < H → chi27 v H a = 1 := fun h h' => by unfold chi27; simp [h, h']
  have cb : v < b → b < H → chi27 v H b = 1 := fun h h' => by unfold chi27; simp [h, h']
  rcases le_or_gt a v with h1 | h1
  · rcases le_or_gt H b with h2 | h2
    · have hvH : v ≤ H := by linarith
      rw [← integral_add_adjacent_intervals (ker_int27 v D U ha h1 hH0) (ker_int27 v D U hv (hvH.trans h2) hH0),
        ← integral_add_adjacent_intervals (ker_int27 v D U hv hvH hH0) (ker_int27 v D U hH0 h2 hH0),
        z a v h1 (Or.inl le_rfl), z H b h2 (Or.inr le_rfl)]
      have := ker_full27 hv hD hU
      rw [← hH] at this
      linarith
    · rcases le_or_gt b v with h3 | h3
      · rw [z a b hab (Or.inl h3)]; linarith
      · rw [cb h3 h2]; linarith
  · rcases le_or_gt H a with h2 | h2
    · rw [z a b hab (Or.inr h2)]; linarith
    · rw [ca h1 h2]; linarith

end Dispersion
