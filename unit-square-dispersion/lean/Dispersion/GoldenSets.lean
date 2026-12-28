/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.PlaneUniform

/-! The points of the golden lattice in a square, scaled to the unit square: sets of exactly `N` points for every `N`,
with `N * disp → φ³/√5`. -/

open Finset Filter Topology

namespace Dispersion

/-- `P` is the set of ALL points of the golden lattice in the open square `(x, x+R) × (y, y+R)`, scaled to the unit square. -/
def GoldenIn (x y R : ℝ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ q : ℝ × ℝ, q ∈ P ↔ (0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1) ∧
    ∃ a b : ℤ, x + R * q.1 = a + b * ((1 + √5) / 2) ∧ y + R * q.2 = a + b * ((1 - √5) / 2)

lemma golden_disp_le {x y R : ℝ} (hR : 0 < R) {P : Finset (ℝ × ℝ)} (hP : GoldenIn x y R P) : disp P ≤ (2 + √5) / R ^ 2 := by
  refine csSup_le ⟨0, 0, 0, 0, 0, ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, fun p _ hp => ?_⟩, by simp⟩ ?_
  · linarith [hp.1, hp.2.1]
  rintro B ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
  rw [le_div_iff₀ (by positivity)]
  by_contra hcon
  push Not at hcon
  have hA : 2 + Upper.s < (R * (b - a)) * (R * (d - c)) := by unfold Upper.s; nlinarith
  have hb : 0 < b - a := by
    rcases h2.lt_or_eq with h | h
    · linarith
    · subst h; have := Upper.s_pos; simp at hA; linarith
  obtain ⟨X, Y, ⟨m, n, hX, hY⟩, g1, g2, g3, g4⟩ := Upper.lattice_point (x + R * a) (y + R * c) _ _ (mul_pos hR hb) hA
  have e1 : a < (X - x) / R := by rw [lt_div_iff₀ hR]; linarith
  have e2 : (X - x) / R < b := by rw [div_lt_iff₀ hR]; linarith
  have e3 : c < (Y - y) / R := by rw [lt_div_iff₀ hR]; linarith
  have e4 : (Y - y) / R < d := by rw [div_lt_iff₀ hR]; linarith
  refine h7 ((X - x) / R, (Y - y) / R) ((hP _).2 ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
    by simp only; linarith⟩, m, n, ?_, ?_⟩) ⟨e1, e2, e3, e4⟩
  · simp only; rw [mul_div_cancel₀ _ hR.ne']; rw [hX]; unfold Upper.φ Upper.s; ring
  · simp only; rw [mul_div_cancel₀ _ hR.ne']; rw [hY]; unfold Upper.ψ Upper.s; ring

/-- A constant for the area count. -/
noncomputable def cM : ℝ := |(1:ℝ)| + |(1:ℝ)| + |Upper.φ| + |Upper.ψ|

lemma golden_card {x y R : ℝ} (hR : 0 < R) {P : Finset (ℝ × ℝ)} (hP : GoldenIn x y R P) :
    √5 * P.card ≤ (R + 2 * cM) ^ 2 := by
  classical
  have hdet : |(1:ℝ) * Upper.ψ - 1 * Upper.φ| = √5 := by
    have : (1:ℝ) * Upper.ψ - 1 * Upper.φ = -Upper.s := by linarith [Upper.φ_sub_ψ]
    rw [this, abs_neg, abs_of_pos Upper.s_pos]; rfl
  have hch : ∀ q : P, ∃ i : ℤ × ℤ, x + R * q.1.1 = i.1 + i.2 * ((1 + √5) / 2) ∧ y + R * q.1.2 = i.1 + i.2 * ((1 - √5) / 2) := by
    rintro ⟨q, hq⟩
    obtain ⟨-, a, b, h1, h2⟩ := (hP q).1 hq
    exact ⟨(a, b), h1, h2⟩
  choose g hg using hch
  have ginj : Function.Injective g := by
    intro q q' h
    have h1 := hg q
    have h2 := hg q'
    rw [h] at h1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact mul_left_cancel₀ hR.ne' (by linarith [h1.1, h2.1])
    · exact mul_left_cancel₀ hR.ne' (by linarith [h1.2, h2.2])
  have hne : (1:ℝ) * Upper.ψ - 1 * Upper.φ ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; have : (0:ℝ) < √5 := Upper.s_pos; linarith
  have key := lattice_count28 (u := (1, 1)) (v := (Upper.φ, Upper.ψ)) hne (-x, -y) hR (univ.image g) (by
    intro i hi
    obtain ⟨q, -, rfl⟩ := mem_image.1 hi
    obtain ⟨k1, k2⟩ := hg q
    obtain ⟨⟨j1, j2, j3, j4⟩, -⟩ := (hP q.1).1 q.2
    have l1 : 0 < R * q.1.1 := mul_pos hR j1
    have l2 : R * q.1.1 < R := by nlinarith
    have l3 : 0 < R * q.1.2 := mul_pos hR j3
    have l4 : R * q.1.2 < R := by nlinarith
    simp only [Upper.φ, Upper.ψ, Upper.s]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [card_image_of_injective _ ginj, card_univ, Fintype.card_coe] at key
  simp only at key
  rw [hdet] at key
  exact key

/-- **Golden sets are asymptotically optimal.** For every `ε > 0` and all large `N`: whenever an open axis-parallel square, anywhere
in the plane, holds exactly `N` points of the golden lattice, the scaled set `P` has `|N * disp P - φ³/√5| ≤ ε`. -/
theorem golden_optimal {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y R : ℝ, 0 < R → ∀ P : Finset (ℝ × ℝ), GoldenIn x y R P →
    P.card = N → |(N : ℝ) * disp P - Real.goldenRatio ^ 3 / √5| ≤ ε := by
  have s0 : (0:ℝ) < √5 := Upper.s_pos
  have M0 : 0 ≤ cM := by unfold cM; positivity
  have rt : Tendsto (fun N : ℕ => √(√5 * N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop s0)
  have lim : Tendsto (fun N : ℕ => (2 + √5) / √5 * (1 / (1 - 2 * cM / √(√5 * N))) ^ 2) atTop
      (𝓝 ((2 + √5) / √5 * (1 / (1 - 0)) ^ 2)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop rt)) (by norm_num)).pow 2).const_mul _
  have e0 : (2 + √5) / √5 * (1 / (1 - 0)) ^ 2 = (2 + √5) / √5 := by norm_num
  rw [e0] at lim
  obtain ⟨N₁, h1⟩ := all_sets27 hε
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (2 + √5) / √5 < (2 + √5) / √5 + ε by linarith)))
  obtain ⟨N₃, h3⟩ := eventually_atTop.1 (rt.eventually_gt_atTop (2 * cM + 1))
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN x y R hR P hP hc => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hN
  have N0 : (0:ℝ) < N := by exact_mod_cast n4
  have hsq : InSquare P := fun p hp => by
    obtain ⟨⟨a, b, c, d⟩, -⟩ := (hP p).1 hp
    exact ⟨a.le, b.le, c.le, d.le⟩
  have low := h1 N n1 P hsq hc
  rw [div_le_iff₀ N0] at low
  have up := h2 N n2
  have big := h3 N n3
  set r := √(√5 * N) with hr
  have r2 : r ^ 2 = √5 * N := Real.sq_sqrt (by positivity)
  have hcard := golden_card hR hP
  rw [hc, ← r2] at hcard
  have hRr : r - 2 * cM ≤ R := by linarith [(le_abs_self r).trans (abs_le_of_sq_le_sq hcard (by linarith))]
  have d0 : 0 < r - 2 * cM := by linarith
  have r0 : 0 < r := by linarith
  have hd := golden_disp_le hR hP
  have hd2 : disp P ≤ (2 + √5) / (r - 2 * cM) ^ 2 := hd.trans (by gcongr)
  have e : (2 + √5) / √5 * (1 / (1 - 2 * cM / r)) ^ 2 = N * ((2 + √5) / (r - 2 * cM) ^ 2) := by
    have : (N:ℝ) = r ^ 2 / √5 := by rw [r2]; field_simp
    rw [this]
    have : 1 - 2 * cM / r = (r - 2 * cM) / r := by field_simp
    rw [this]
    field_simp
  rw [e] at up
  have hu := (mul_le_mul_of_nonneg_left hd2 N0.le).trans up.le
  rw [abs_le, ← gold_const27]
  rw [← gold_const27] at low
  constructor <;> linarith

/-- An infinite set with an injective real height and finite sublevel sets has, for every `N`, a level with exactly `N` points below. -/
lemma exact_level {α : Type*} {T : Set α} {f : α → ℝ} (hf : Set.InjOn f T) (hfin : ∀ r, {z ∈ T | f z < r}.Finite)
    (hinf : ∀ r, ∃ z ∈ T, r < f z) (N : ℕ) : ∃ p ∈ T, {z ∈ T | f z < f p}.ncard = N := by
  have hmin : ∀ r, ∃ p ∈ T, r < f p ∧ ∀ z ∈ T, r < f z → f p ≤ f z := by
    intro r
    obtain ⟨w, hw, hrw⟩ := hinf r
    have F : {z ∈ T | r < f z ∧ f z < f w + 1}.Finite := (hfin (f w + 1)).subset (fun z hz => ⟨hz.1, hz.2.2⟩)
    obtain ⟨p, hp, hpm⟩ := F.exists_minimalFor f _ ⟨w, hw, hrw, by linarith⟩
    refine ⟨p, hp.1, hp.2.1, fun z hz hrz => ?_⟩
    by_contra hc
    push Not at hc
    have := hpm (j := z) ⟨hz, hrz, by linarith [hp.2.2]⟩ hc.le
    linarith
  induction N with
  | zero =>
    obtain ⟨w, hw, -⟩ := hinf 0
    rcases (({z ∈ T | f z < f w}).eq_empty_or_nonempty) with h | h
    · exact ⟨w, hw, by rw [h, Set.ncard_empty]⟩
    · obtain ⟨p, hp, hpm⟩ := (hfin (f w)).exists_minimalFor f _ h
      refine ⟨p, hp.1, ?_⟩
      have : {z ∈ T | f z < f p} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 (fun z hz => ?_)
        have := hpm (j := z) ⟨hz.1, hz.2.trans hp.2⟩ hz.2.le
        linarith [hz.2]
      rw [this, Set.ncard_empty]
  | succ N ih =>
    obtain ⟨p, hp, hc⟩ := ih
    obtain ⟨q, hq, hpq, hm⟩ := hmin (f p)
    refine ⟨q, hq, ?_⟩
    have : {z ∈ T | f z < f q} = insert p {z ∈ T | f z < f p} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy (f z) (f p) with h | h | h
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl (hf h1 hp h)
        · linarith [hm z h1 h]
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hp, hpq⟩
        · exact ⟨h1, h2.trans hpq⟩
    rw [this, Set.ncard_insert_of_notMem (fun h => lt_irrefl _ h.2) (hfin _), hc]

/-- Integer combinations of `1` and `√5` determine their coefficients. -/
lemma int_sqrt5 {m n : ℤ} (h : (m : ℝ) + n * √5 = 0) : n = 0 := by
  by_contra hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have irr : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  refine irr ⟨-m / n, ?_⟩
  push_cast
  field_simp
  linarith

/-- For every real `t` outside `ℤ + ℤφ` and every `N`, some square `(t, t+R) × (0, R)` holds exactly `N` points of the lattice. -/
theorem golden_exists_at {t : ℝ} (ht : t ∉ Set.range (fun i : ℤ × ℤ => (i.1 : ℝ) + i.2 * Upper.φ)) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ P : Finset (ℝ × ℝ), GoldenIn t 0 R P ∧ P.card = N := by
  classical
  let X : ℤ × ℤ → ℝ := fun i => i.1 + i.2 * Upper.φ - t
  let Y : ℤ × ℤ → ℝ := fun i => i.1 + i.2 * Upper.ψ
  let T : Set (ℤ × ℤ) := {i | 0 < X i ∧ 0 < Y i}
  let f : ℤ × ℤ → ℝ := fun i => max (X i) (Y i)
  have hs : Upper.s = √5 := rfl
  have xinj : ∀ i j, X i = X j → i = j := by
    intro i j h
    simp only [X, Upper.φ, hs] at h
    have h1 := int_sqrt5 (m := 2 * (i.1 - j.1) + (i.2 - j.2)) (n := i.2 - j.2) (by push_cast; linarith)
    have h2 : i.2 = j.2 := by omega
    rw [h2] at h
    exact Prod.ext (by exact_mod_cast (by linarith : (i.1:ℝ) = j.1)) h2
  have yinj : ∀ i j, Y i = Y j → i = j := by
    intro i j h
    simp only [Y, Upper.ψ, hs] at h
    have h1 := int_sqrt5 (m := 2 * (i.1 - j.1) + (i.2 - j.2)) (n := -(i.2 - j.2)) (by push_cast; linarith)
    have h2 : i.2 = j.2 := by omega
    rw [h2] at h
    exact Prod.ext (by exact_mod_cast (by linarith : (i.1:ℝ) = j.1)) h2
  have xy : ∀ i j, X i ≠ Y j := by
    intro i j h
    refine ht ⟨(i.1 - j.1 - j.2, i.2 + j.2), ?_⟩
    simp only [X, Y] at h
    have : Upper.ψ = 1 - Upper.φ := by linarith [Upper.φ_add_ψ]
    rw [this] at h
    push_cast
    linarith
  have hf : Set.InjOn f T := by
    intro i _ j _ h
    simp only [f] at h
    rcases max_choice (X i) (Y i) with h1 | h1 <;> rcases max_choice (X j) (Y j) with h2 | h2 <;> rw [h1, h2] at h
    · exact xinj _ _ h
    · exact absurd h (xy _ _)
    · exact absurd h.symm (xy _ _)
    · exact yinj _ _ h
  have hne : (1:ℝ) * Upper.ψ - 1 * Upper.φ ≠ 0 := by
    have := Upper.s_pos; have := Upper.φ_sub_ψ; intro h; linarith
  have hfin : ∀ r, {z ∈ T | f z < r}.Finite := by
    intro r
    by_contra hin
    have r1 : (0:ℝ) < max r 1 := lt_max_of_lt_right one_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((max r 1 + 2 * (|(1:ℝ)| + |(1:ℝ)| + |Upper.φ| + |Upper.ψ|)) ^ 2 / |(1:ℝ) * Upper.ψ - 1 * Upper.φ|)
    obtain ⟨I, hI1, hI2⟩ := Set.Infinite.exists_subset_card_eq hin n
    have := lattice_count28 (u := (1, 1)) (v := (Upper.φ, Upper.ψ)) hne (-t, 0) r1 I (fun i hi => by
      obtain ⟨⟨k1, k2⟩, k3⟩ := hI1 hi
      have k4 := (le_max_left (X i) (Y i)).trans (k3.le.trans (le_max_left r 1))
      have k5 := (le_max_right (X i) (Y i)).trans (k3.le.trans (le_max_left r 1))
      simp only [X, Y] at k1 k2 k4 k5
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩)
    rw [hI2] at this
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hn
    simp only at this
    linarith
  have hinf : ∀ r, ∃ z ∈ T, r < f z := by
    intro r
    obtain ⟨x, y, ⟨a, b, hx, hy⟩, h1, h2, h3, h4⟩ := Upper.lattice_point (t + max r 0) 0 3 3 (by norm_num) (by
      have := Upper.s_lt; linarith)
    have r1 := le_max_left r 0
    have r2 := le_max_right r 0
    exact ⟨(a, b), ⟨by simp only [X]; linarith, by simp only [Y]; linarith⟩, lt_max_of_lt_left (by simp only [X]; linarith)⟩
  obtain ⟨p, hp, hc⟩ := exact_level hf hfin hinf N
  have hR : 0 < f p := lt_max_of_lt_left hp.1
  refine ⟨f p, hR, (hfin (f p)).toFinset.image (fun i => (X i / f p, Y i / f p)), ?_, ?_⟩
  · rintro ⟨q1, q2⟩
    simp only [mem_image, Set.Finite.mem_toFinset, zero_add]
    constructor
    · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      have h5 := (le_max_left (X i) (Y i)).trans_lt h3
      have h6 := (le_max_right (X i) (Y i)).trans_lt h3
      refine ⟨⟨div_pos h1 hR, (div_lt_one hR).2 h5, div_pos h2 hR, (div_lt_one hR).2 h6⟩, i.1, i.2, ?_, ?_⟩
      · rw [mul_div_cancel₀ _ hR.ne']; simp only [X, Upper.φ, hs]; ring
      · rw [mul_div_cancel₀ _ hR.ne']; simp only [Y, Upper.ψ, hs]
    · rintro ⟨⟨h1, h2, h3, h4⟩, a, b, h5, h6⟩
      have e1 : X (a, b) = f p * q1 := by simp only [X, Upper.φ, hs]; linarith
      have e2 : Y (a, b) = f p * q2 := by simp only [Y, Upper.ψ, hs]; linarith
      refine ⟨(a, b), ⟨⟨by rw [e1]; positivity, by rw [e2]; positivity⟩, ?_⟩, ?_⟩
      · show max (X (a, b)) (Y (a, b)) < f p
        rw [e1, e2]
        exact max_lt (by nlinarith) (by nlinarith)
      · rw [e1, e2, mul_div_cancel_left₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne']
  · rw [card_image_of_injOn, ← Set.ncard_eq_toFinset_card _ (hfin (f p)), hc]
    intro i _ j _ h
    have := (Prod.mk.inj h).1
    exact xinj i j ((div_left_inj' hR.ne').1 this)

lemma sqrt2_not : √2 ∉ Set.range (fun i : ℤ × ℤ => (i.1 : ℝ) + i.2 * Upper.φ) := by
  rintro ⟨⟨m, n⟩, h⟩
  have hs : Upper.s = √5 := rfl
  simp only [Upper.φ, hs] at h
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have e : (((2 * m + n) ^ 2 + 5 * n ^ 2 - 8 : ℤ) : ℝ) + ((2 * (2 * m + n) * n : ℤ) : ℝ) * √5 = 0 := by
    have : 2 * √2 = (2 * m + n) + n * √5 := by linarith
    have h3 : (2 * √2) * (2 * √2) = 8 := by linarith
    rw [this] at h3
    push_cast
    linear_combination h3 - (n:ℝ) ^ 2 * h5
  have z := int_sqrt5 e
  rw [z, Int.cast_zero, zero_mul, add_zero] at e
  have e1 : (2 * m + n) ^ 2 + 5 * n ^ 2 - 8 = 0 := by exact_mod_cast e
  rcases mul_eq_zero.1 z with z | z
  · have z' : 2 * m + n = 0 := by omega
    rw [z'] at e1
    omega
  · subst z
    have : m ^ 2 = 2 := by linarith
    have a : m < 2 := by nlinarith
    have b : -2 < m := by nlinarith
    interval_cases m <;> omega

/-- **Lemma 4.3 (i)** with the corner `(√2, 0)`. -/
theorem golden_exists_sqrt2 (N : ℕ) : ∃ R : ℝ, 0 < R ∧ ∃ P : Finset (ℝ × ℝ), GoldenIn √2 0 R P ∧ P.card = N :=
  golden_exists_at sqrt2_not N

/-- **Exactly `N` points.** For some `t`, and for every `N`, some square `(t, t+R) × (0, R)` holds exactly `N` points of the lattice. -/
theorem golden_exists : ∃ t : ℝ, ∀ N : ℕ, ∃ R : ℝ, 0 < R ∧ ∃ P : Finset (ℝ × ℝ), GoldenIn t 0 R P ∧ P.card = N :=
  ⟨√2, golden_exists_sqrt2⟩

end Dispersion
