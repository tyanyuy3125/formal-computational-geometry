/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.PairInt27
import Dispersion.Sweep27

/-! The finite inequality for generic point sets. -/

open Finset MeasureTheory intervalIntegral

namespace Dispersion

lemma len_eq27 (lo hi b t s : ℝ) :
    trap27 (hi - lo) (lo - b) (t - hi) s = max 0 (min lo (t - s) - max b (hi - s)) := by
  unfold trap27
  congr 1
  have m1 := min_le_left lo (t - s)
  have m2 := min_le_right lo (t - s)
  have m3 := le_max_left b (hi - s)
  have m4 := le_max_right b (hi - s)
  apply le_antisymm
  · set A := min (min (lo - b) (s - (hi - lo))) (min (t - hi) (hi - lo + (lo - b) + (t - hi) - s)) with hA
    have a1 : A ≤ lo - b := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : A ≤ s - (hi - lo) := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : A ≤ t - hi := (min_le_right _ _).trans (min_le_left _ _)
    have a4 : A ≤ hi - lo + (lo - b) + (t - hi) - s := (min_le_right _ _).trans (min_le_right _ _)
    rcases min_choice lo (t - s) with h | h <;> rcases max_choice b (hi - s) with h' | h' <;> rw [h, h'] <;> linarith
  · exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

/-- One of `K` disjoint strips has at most the average number of points. -/
lemma pigeon27 (P : Finset (ℝ × ℝ)) {K : ℕ} (hK : 0 < K) {h : ℝ} (hh : 0 < h) :
    ∃ k < K, K * (P.filter (fun z => (k:ℝ) * h < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * h)).card ≤ P.card := by
  classical
  by_contra hcon
  push Not at hcon
  have hdis : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      Disjoint (P.filter (fun z => (i:ℝ) * h < z.2 ∧ z.2 ≤ ((i:ℝ) + 1) * h))
        (P.filter (fun z => (j:ℝ) * h < z.2 ∧ z.2 ≤ ((j:ℝ) + 1) * h)) := by
    have key : ∀ i j : ℕ, i < j → ∀ z : ℝ × ℝ, z.2 ≤ ((i:ℝ) + 1) * h → (j:ℝ) * h < z.2 → False := by
      intro i j hij z h1 h2
      have : ((i:ℝ) + 1) ≤ j := by exact_mod_cast hij
      nlinarith
    intro i _ j _ hij
    refine disjoint_left.2 (fun z hz hz' => ?_)
    have a := (mem_filter.1 hz).2
    have b := (mem_filter.1 hz').2
    rcases lt_or_gt_of_ne hij with g | g
    · exact key i j g z a.2 b.1
    · exact key j i g z b.2 a.1
  have h1 := card_biUnion hdis
  have h2 : ((range K).biUnion (fun k : ℕ => P.filter (fun z => (k:ℝ) * h < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * h))).card ≤ P.card :=
    card_le_card (biUnion_subset.2 (fun _ _ => filter_subset _ _))
  rw [h1] at h2
  have h3 : ∑ _k ∈ range K, P.card < ∑ k ∈ range K, K * (P.filter (fun z => (k:ℝ) * h < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * h)).card :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hK⟩ (fun k hk => hcon k (mem_range.1 hk))
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at h3
  exact absurd (Nat.mul_le_mul_left K h2) (not_le.2 h3)

/-- The three counts at one strip height `s`, combined with the constants of the pair inequality. -/
lemma height27 {ι : Type*} (E : Finset ι) (v D U w : ι → ℝ) {a n C K s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (Hpos : ∀ e ∈ E, 0 < v e + D e + U e) (area : ∀ e ∈ E, w e * (v e + D e + U e) ≤ a)
    (g1 : ∑ e ∈ E, trap27 (v e) (D e) (U e) s ≤ n * s)
    (g2 : C ≤ ∑ e ∈ E, w e * trap27 (v e) (D e) (U e) s)
    (g3 : ∑ e ∈ E, chi27 (v e) (v e + D e + U e) s ≤ (3 + 1 / K) * n) :
    C * s⁻¹ ≤ a * ∑ e ∈ E, ker27 (v e) (D e) (U e) s + a * n * (S27 + be27 / K) * s⁻¹ := by
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have g4 : ∑ e ∈ E, w e * trap27 (v e) (D e) (U e) s ≤ a * ∑ e ∈ E, trap27 (v e) (D e) (U e) s / (v e + D e + U e) := by
    rw [mul_sum]
    refine sum_le_sum (fun e he => ?_)
    have q := mul_le_mul_of_nonneg_right (area e he) (trap_nonneg27 (v e) (D e) (U e) s)
    rw [mul_div_assoc', le_div_iff₀ (Hpos e he)]
    linarith
  have ek : ∑ e ∈ E, ker27 (v e) (D e) (U e) s = (∑ e ∈ E, trap27 (v e) (D e) (U e) s / (v e + D e + U e)) * s⁻¹
      - al27 * ((∑ e ∈ E, trap27 (v e) (D e) (U e) s) * (s ^ 2)⁻¹) - be27 * ((∑ e ∈ E, chi27 (v e) (v e + D e + U e) s) * s⁻¹) := by
    rw [sum_mul, sum_mul, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun e _ => ?_)
    unfold ker27
    rw [div_mul_eq_div_div, div_eq_mul_inv _ s, div_eq_mul_inv _ (s ^ 2), div_eq_mul_inv _ s]
  have g1' : (∑ e ∈ E, trap27 (v e) (D e) (U e) s) * (s ^ 2)⁻¹ ≤ n * s⁻¹ := by
    have : n * s⁻¹ = n * s * (s ^ 2)⁻¹ := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right g1 (by positivity)
  have g3' := mul_le_mul_of_nonneg_right g3 hsi.le
  have g2' := mul_le_mul_of_nonneg_right (g2.trans g4) hsi.le
  have k1 := mul_le_mul_of_nonneg_left g1' (mul_nonneg ha (by linarith : 0 ≤ al27))
  have k3 := mul_le_mul_of_nonneg_left g3' (mul_nonneg ha (by linarith : 0 ≤ be27))
  have eM : a * n * (S27 + be27 / K) * s⁻¹ = a * al27 * (n * s⁻¹) + a * be27 * ((3 + 1 / K) * n * s⁻¹) := by
    rw [← hS]; ring
  rw [ek, eM]
  linarith

/-- The three counts, integrated over the strip heights `s0 ≤ s ≤ s1` with weight `ds/s`. -/
lemma integrate27 {ι : Type*} (E : Finset ι) (v D U w : ι → ℝ) {a n C K s0 s1 : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hK : 1 ≤ K)
    (h0 : 0 < s0) (h01 : s0 ≤ s1)
    (vpos : ∀ e ∈ E, 0 < v e) (Dpos : ∀ e ∈ E, 0 < D e) (Upos : ∀ e ∈ E, 0 < U e) (area : ∀ e ∈ E, w e * (v e + D e + U e) ≤ a)
    (J1 : ∀ s, s0 ≤ s → s ≤ s1 → ∑ e ∈ E, trap27 (v e) (D e) (U e) s ≤ n * s)
    (J2 : ∀ s, s0 ≤ s → s ≤ s1 → C ≤ ∑ e ∈ E, w e * trap27 (v e) (D e) (U e) s)
    (J3 : ∀ s, s0 ≤ s → s ≤ s1 → ∑ e ∈ E, chi27 (v e) (v e + D e + U e) s ≤ (3 + 1 / K) * n) :
    C * (Real.log s1 - Real.log s0) ≤ a * n * (8 + (S27 + be27 / K) * (Real.log s1 - Real.log s0)) := by
  have hs1 : 0 < s1 := h0.trans_le h01
  have Hpos : ∀ e ∈ E, 0 < v e + D e + U e := fun e he => by linarith [vpos e he, Dpos e he, Upos e he]
  obtain ⟨M, hM⟩ : ∃ M, M = a * n * (S27 + be27 / K) := ⟨_, rfl⟩
  have one : ∀ s, s0 ≤ s → s ≤ s1 → C * s⁻¹ ≤ a * ∑ e ∈ E, ker27 (v e) (D e) (U e) s + M * s⁻¹ := fun s hs hs' =>
    hM ▸ height27 E v D U w ha (h0.trans_le hs) Hpos area (J1 s hs hs') (J2 s hs hs') (J3 s hs hs')
  have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume s0 s1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h01]
    exact continuousOn_id.inv₀ (fun s hs => (h0.trans_le hs.1).ne')
  have kint : ∀ e ∈ E, IntervalIntegrable (ker27 (v e) (D e) (U e)) volume s0 s1 := fun e he =>
    ker_int27 _ _ _ h0 h01 (Hpos e he)
  have ksum : IntervalIntegrable (fun s => ∑ e ∈ E, ker27 (v e) (D e) (U e) s) volume s0 s1 := by
    have := IntervalIntegrable.sum E kint
    refine this.congr ?_
    exact fun s _ => Finset.sum_apply s E _
  have total := intervalIntegral.integral_mono_on h01 (hinv.const_mul C) ((ksum.const_mul a).add (hinv.const_mul M))
    (fun s hs => one s hs.1 hs.2)
  rw [intervalIntegral.integral_add (ksum.const_mul a) (hinv.const_mul M), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_inv_of_pos h0 hs1,
    Real.log_div hs1.ne' h0.ne', intervalIntegral.integral_finsetSum kint] at total
  have cut : ∑ e ∈ E, ∫ s in s0..s1, ker27 (v e) (D e) (U e) s ≤ 8 * n := by
    have h1 : ∑ e ∈ E, ∫ s in s0..s1, ker27 (v e) (D e) (U e) s ≤
        ∑ e ∈ E, (chi27 (v e) (v e + D e + U e) s0 + chi27 (v e) (v e + D e + U e) s1) :=
      sum_le_sum (fun e he => ker_cut27 (vpos e he) (Dpos e he) (Upos e he) h0 h01)
    rw [sum_add_distrib] at h1
    have h2 := J3 s0 le_rfl h01
    have h3 := J3 s1 h01 le_rfl
    have h4 : 1 / K ≤ 1 := by rw [div_le_one (by linarith)]; exact hK
    have h5 : (3 + 1 / K) * n ≤ 4 * n := mul_le_mul_of_nonneg_right (by linarith) hn
    linarith
  have h6 := mul_le_mul_of_nonneg_left cut ha
  have h7 : a * n * (8 + (S27 + be27 / K) * (Real.log s1 - Real.log s0))
      = a * (8 * n) + M * (Real.log s1 - Real.log s0) := by rw [hM]; ring
  rw [h7]
  linarith

set_option maxHeartbeats 800000 in
/-- **Finite inequality.** `P`: points of the open unit square, distinct abscissae, distinct ordinates, all empty boxes of area `≤ a`. -/
theorem core27 {P : Finset (ℝ × ℝ)} (hin : ∀ z ∈ P, 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1)
    (hx : ∀ z ∈ P, ∀ w ∈ P, z.1 = w.1 → z = w) (hy : ∀ z ∈ P, ∀ w ∈ P, z.2 = w.2 → z = w)
    {a : ℝ} (ha : 0 ≤ a) (hbox : ∀ x0 x1 y0 y1, EmptyBox P x0 x1 y0 y1 → (x1 - x0) * (y1 - y0) ≤ a)
    {K : ℕ} (hK : 0 < K) {s0 s1 : ℝ} (h0 : 0 < s0) (h01 : s0 ≤ s1) (hK1 : K * s1 ≤ 1) (has : 2 * a ≤ s0) :
    (1 - K * s1) * (1 - 2 * a / s0) * (Real.log s1 - Real.log s0)
      ≤ a * P.card * (8 + (S27 + be27 / K) * (Real.log s1 - Real.log s0)) := by
  classical
  obtain ⟨a1, a2, b1, b2, hS⟩ := const_bd27
  have hs1 : 0 < s1 := h0.trans_le h01
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨k, hkK, hpig⟩ := pigeon27 P hK hs1
  set c : ℝ := (k:ℝ) * s1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hck : c + s1 ≤ K * s1 := by
    have : ((k:ℝ) + 1) ≤ K := by exact_mod_cast hkK
    nlinarith
  set Q := P.filter (fun z => c < z.2) with hQdef
  have QP : ∀ z ∈ Q, z ∈ P := fun z hz => (mem_filter.1 hz).1
  have hQc : ∀ z ∈ Q, c < z.2 := fun z hz => (mem_filter.1 hz).2
  have hQ2 : ∀ z ∈ Q, c < z.2 ∧ z.2 < 1 := fun z hz => ⟨hQc z hz, (hin z (QP z hz)).2.2.2⟩
  have hQx : ∀ z ∈ Q, ∀ w ∈ Q, z.1 = w.1 → z = w := fun z hz w hw => hx z (QP z hz) w (QP w hw)
  have hQy : ∀ z ∈ Q, ∀ w ∈ Q, z.2 = w.2 → z = w := fun z hz w hw => hy z (QP z hz) w (QP w hw)
  have hdat := exists_data27 hQ2
  choose! bt hbt using hdat
  set b := fun e => (bt e).1 with hb
  set t := fun e => (bt e).2 with ht
  have hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e) := hbt
  set E := pairs27 Q with hE
  set lo := fun e : (ℝ × ℝ) × (ℝ × ℝ) => min e.1.2 e.2.2 with hlo
  set hi := fun e : (ℝ × ℝ) × (ℝ × ℝ) => max e.1.2 e.2.2 with hhi
  set v := fun e => hi e - lo e with hv
  set D := fun e => lo e - b e with hDd
  set U := fun e => t e - hi e with hUd
  set w := fun e : (ℝ × ℝ) × (ℝ × ℝ) => e.2.1 - e.1.1 with hw
  have sumH : ∀ e, v e + D e + U e = t e - b e := fun e => by simp only [hv, hDd, hUd]; ring
  have wpos : ∀ e ∈ E, 0 < w e := fun e he => sub_pos.2 (mem_pairs27.1 he).2.1
  have vpos : ∀ e ∈ E, 0 < v e := by
    intro e he
    obtain ⟨⟨m1, m2⟩, l, -⟩ := mem_pairs27.1 he
    refine sub_pos.2 (min_lt_max.2 (fun h => ?_))
    rw [hQy _ m1 _ m2 h] at l
    exact lt_irrefl _ l
  have Dpos : ∀ e ∈ E, 0 < D e := fun e he => sub_pos.2 (hd e he).2.1
  have Upos : ∀ e ∈ E, 0 < U e := fun e he => sub_pos.2 (hd e he).2.2.1
  have Hpos : ∀ e ∈ E, 0 < v e + D e + U e := fun e he => by linarith [vpos e he, Dpos e he, Upos e he]
  have area : ∀ e ∈ E, w e * (v e + D e + U e) ≤ a := by
    intro e he
    obtain ⟨⟨m1, m2⟩, l, -⟩ := mem_pairs27.1 he
    have d := hd e he
    rw [sumH]
    refine hbox _ _ _ _ ⟨(hin _ (QP _ m1)).1.le, l.le, (hin _ (QP _ m2)).2.1.le, hc0.trans d.1, ?_, d.2.2.2.1, ?_⟩
    · linarith [Hpos e he, sumH e]
    · intro z hz h
      have hzQ : z ∈ Q := mem_filter.2 ⟨hz, d.1.trans_lt h.2.2.1⟩
      rcases d.2.2.2.2.2.1 z hzQ h.1 h.2.1 with g | g
      · linarith [h.2.2.1]
      · linarith [h.2.2.2]
  -- the life intervals
  let I := fun (s : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)) => Set.Ico (max (b e) (hi e - s)) (min (lo e) (t e - s))
  have volI : ∀ s e, ∫ y, (I s e).indicator (fun _ => (1:ℝ)) y = trap27 (v e) (D e) (U e) s := by
    intro s e
    rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one, len_eq27]
    simp only [I, Measure.real, Real.volume_Ico]
    rw [ENNReal.toReal_ofReal', max_comm]
  have intI : ∀ s e, Integrable ((I s e).indicator (fun _ => (1:ℝ))) := fun s e =>
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp [I]))
  have filt : ∀ (s y : ℝ), E.filter (fun e => y ∈ I s e) =
      (pairs27 Q).filter (fun e => max (b e) (max e.1.2 e.2.2 - s) ≤ y ∧ y < min (min e.1.2 e.2.2) (t e - s)) := fun s y => rfl
  -- count 1, integrated
  have J1 : ∀ s, 0 < s → ∑ e ∈ E, trap27 (v e) (D e) (U e) s ≤ P.card * s := by
    intro s hs
    have e1 : ∑ e ∈ E, trap27 (v e) (D e) (U e) s = ∫ y, ∑ e ∈ E, (I s e).indicator (fun _ => (1:ℝ)) y := by
      rw [integral_finsetSum _ (fun e _ => intI s e)]
      exact sum_congr rfl (fun e _ => (volI s e).symm)
    have i2 : ∀ z : ℝ × ℝ, Integrable ((Set.Ico (z.2 - s) z.2).indicator (fun _ => (1:ℝ))) := fun z =>
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have e2 : ∫ y, ∑ z ∈ Q, (Set.Ico (z.2 - s) z.2).indicator (fun _ => (1:ℝ)) y = Q.card * s := by
      rw [integral_finsetSum _ (fun z _ => i2 z)]
      have : ∀ z ∈ Q, ∫ y, (Set.Ico (z.2 - s) z.2).indicator (fun _ => (1:ℝ)) y = s := by
        intro z _
        rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (by linarith)]
        ring
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have hle : ∑ e ∈ E, trap27 (v e) (D e) (U e) s ≤ Q.card * s := by
      rw [e1, ← e2]
      refine integral_mono (integrable_finsetSum _ (fun e _ => intI s e)) (integrable_finsetSum _ (fun z _ => i2 z)) (fun y => ?_)
      have h1 := count_alive27 hQx hd y s
      rw [← filt] at h1
      simp only [Set.indicator_apply]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
      exact_mod_cast h1
    have : (Q.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card (filter_subset _ _)
    exact hle.trans (by gcongr)
  -- cover, integrated
  have J2 : ∀ s, s0 ≤ s → s ≤ s1 → (1 - K * s1) * (1 - 2 * a / s0) ≤ ∑ e ∈ E, w e * trap27 (v e) (D e) (U e) s := by
    intro s hs hs'
    have hsp : 0 < s := h0.trans_le hs
    have q0 : 0 ≤ 1 - 2 * a / s0 := by rw [sub_nonneg, div_le_one h0]; exact has
    have q1 : 1 - 2 * a / s0 ≤ 1 - 2 * (a / s) := by
      have : a / s ≤ a / s0 := by gcongr
      rw [mul_div_assoc]; linarith
    have hcs : c ≤ 1 - s := by linarith
    have e1 : ∑ e ∈ E, w e * trap27 (v e) (D e) (U e) s = ∫ y, ∑ e ∈ E, w e * (I s e).indicator (fun _ => (1:ℝ)) y := by
      rw [integral_finsetSum _ (fun e _ => (intI s e).const_mul _)]
      exact sum_congr rfl (fun e _ => by rw [MeasureTheory.integral_const_mul, volI s e])
    have i2 : Integrable ((Set.Ico c (1 - s)).indicator (fun _ => 1 - 2 * a / s0)) :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    have e2 : ∫ y, (Set.Ico c (1 - s)).indicator (fun _ => 1 - 2 * a / s0) y = (1 - s - c) * (1 - 2 * a / s0) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hcs]
    calc (1 - K * s1) * (1 - 2 * a / s0) ≤ (1 - s - c) * (1 - 2 * a / s0) :=
          mul_le_mul_of_nonneg_right (by linarith) q0
      _ ≤ _ := by
        rw [e1, ← e2]
        refine integral_mono i2 (integrable_finsetSum _ (fun e _ => (intI s e).const_mul _)) (fun y => ?_)
        have nn : 0 ≤ ∑ e ∈ E, w e * (I s e).indicator (fun _ => (1:ℝ)) y :=
          sum_nonneg (fun e he => mul_nonneg (wpos e he).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        by_cases hyI : y ∈ Set.Ico c (1 - s)
        · have h1 := cover27 (Q := Q) (c := c) hd (fun z hz => ⟨(hin z (QP z hz)).1, (hin z (QP z hz)).2.1⟩)
            (a := a) (s := s) (y := y) hsp hyI.1 (by linarith [hyI.2]) (fun x0 x1 g1 g2 g3 g4 => by
              have := hbox x0 x1 y (y + s) ⟨g1, g2, g3, hc0.trans hyI.1, by linarith, by linarith [hyI.2], fun z hz h =>
                g4 z (mem_filter.2 ⟨hz, hyI.1.trans_lt h.2.2.1⟩) h⟩
              simpa using this)
          rw [← filt] at h1
          simp only [Set.indicator_of_mem hyI]
          refine q1.trans (h1.trans (le_of_eq ?_))
          rw [sum_filter]
          refine sum_congr rfl (fun e _ => ?_)
          by_cases h : y ∈ I s e <;> simp [h, hw]
        · simp only [Set.indicator_of_notMem hyI]
          exact nn
  -- count 2
  have J3 : ∀ s, 0 < s → s ≤ s1 → ∑ e ∈ E, chi27 (v e) (v e + D e + U e) s ≤ (3 + 1 / K) * P.card := by
    intro s _ hs'
    have h1 := count_born27 hQx hQy hd hQc s
    have e1 : ∑ e ∈ E, chi27 (v e) (v e + D e + U e) s =
        ((pairs27 Q).filter (fun e => max e.1.2 e.2.2 - min e.1.2 e.2.2 < s ∧ s < t e - b e)).card := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl (fun e _ => ?_)
      rw [sumH]
      unfold chi27
      simp only [Set.indicator_apply, Set.mem_Ioo, hv, hlo, hhi, Nat.cast_one]
    have h2 : (Q.filter (fun z => z.2 ≤ c + s)).card ≤ (P.filter (fun z => (k:ℝ) * s1 < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * s1)).card := by
      refine card_le_card (fun z hz => ?_)
      obtain ⟨hz, g⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨QP z hz, hQc z hz, by rw [add_mul, one_mul]; linarith⟩
    have h3 : (Q.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have h4 : (K:ℝ) * ((P.filter (fun z => (k:ℝ) * s1 < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * s1)).card : ℝ) ≤ P.card := by exact_mod_cast hpig
    have h5 : ((P.filter (fun z => (k:ℝ) * s1 < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * s1)).card : ℝ) ≤ 1 / K * P.card := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; linarith
    have h6 : (((pairs27 Q).filter (fun e => max e.1.2 e.2.2 - min e.1.2 e.2.2 < s ∧ s < t e - b e)).card : ℝ)
        ≤ 3 * Q.card + (Q.filter (fun z => z.2 ≤ c + s)).card := by exact_mod_cast h1
    have h7 : ((Q.filter (fun z => z.2 ≤ c + s)).card : ℝ) ≤ (P.filter (fun z => (k:ℝ) * s1 < z.2 ∧ z.2 ≤ ((k:ℝ) + 1) * s1)).card := by
      exact_mod_cast h2
    rw [e1]
    linarith
  exact integrate27 E v D U w ha (Nat.cast_nonneg _) hKr h0 h01 vpos Dpos Upos area
    (fun s hs _ => J1 s (h0.trans_le hs)) J2 (fun s hs hs' => J3 s (h0.trans_le hs) hs')

end Dispersion
