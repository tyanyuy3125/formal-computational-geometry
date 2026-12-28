/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Final27

/-! Sets in the whole plane, in particular finite unions of translates of ANY lattice:
`density * largest empty box of the plane ≥ φ³/√5`, with equality for the golden lattice. -/

open Finset Filter Topology MeasureTheory

namespace Dispersion

/-- Every axis-parallel open box of the plane without a point of `P` has area at most `A`. -/
def BoxesLe28 (P : Set (ℝ × ℝ)) (A : ℝ) : Prop :=
  ∀ a b c d : ℝ, a ≤ b → c ≤ d → (∀ p ∈ P, ¬ (a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)) → (b - a) * (d - c) ≤ A

/-- `P` meets the closed square of side `R` with lower left corner `(x,y)` only in points of `F`. -/
def CoversSq28 (P : Set (ℝ × ℝ)) (F : Finset (ℝ × ℝ)) (x y R : ℝ) : Prop :=
  ∀ p ∈ P, x ≤ p.1 → p.1 ≤ x + R → y ≤ p.2 → p.2 ≤ y + R → p ∈ F

/-- **Sets in the plane.** If all empty boxes of `P` have area `≤ A`, then every large square, wherever it lies, holds at least
`(φ³/√5 - ε) R² / A` points. -/
theorem plane28 {P : Set (ℝ × ℝ)} {A : ℝ} (h : BoxesLe28 P A) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x y : ℝ, ∀ F : Finset (ℝ × ℝ), CoversSq28 P F x y R →
      (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ A * F.card := by
  classical
  have hA : 0 ≤ A := by simpa using h 0 0 0 0 le_rfl le_rfl (fun p _ hp => by linarith [hp.1, hp.2.1])
  rcases le_or_gt (Real.goldenRatio ^ 3 / √5 - ε) 0 with hc | hc
  · refine ⟨1, one_pos, fun R _ x y F _ => ?_⟩
    have h1 : (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg R)
    exact h1.trans (by positivity)
  obtain ⟨N₁, hN₁⟩ := all_sets27 hε
  obtain ⟨N₀, h01, hN⟩ : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ P : Finset (ℝ × ℝ), InSquare P → P.card = N →
      (Real.goldenRatio ^ 3 / √5 - ε) / N ≤ disp P :=
    ⟨max N₁ 1, le_max_right _ _, fun N h => hN₁ N ((le_max_left _ _).trans h)⟩
  set κ := Real.goldenRatio ^ 3 / √5 - ε with hκ
  have hq : 0 ≤ A * N₀ / κ := by positivity
  refine ⟨A * N₀ / κ + 1, by linarith, fun R hR x y F hF => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have big : A * N₀ < κ * R ^ 2 := by
    have h1 : A * N₀ / κ < R ^ 2 := by nlinarith
    rw [div_lt_iff₀ hc] at h1; linarith
  let G : Finset (ℝ × ℝ) := (F.filter (fun p => (x ≤ p.1 ∧ p.1 ≤ x + R) ∧ y ≤ p.2 ∧ p.2 ≤ y + R)).image
    (fun p => ((p.1 - x) / R, (p.2 - y) / R))
  have hG : InSquare G := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨-, ⟨k1, k2⟩, k3, k4⟩ := mem_filter.1 hp
    refine ⟨div_nonneg (by linarith) hR0.le, ?_, div_nonneg (by linarith) hR0.le, ?_⟩
    · rw [div_le_one hR0]; linarith
    · rw [div_le_one hR0]; linarith
  have hGF : G.card ≤ F.card := card_image_le.trans (card_filter_le _ _)
  obtain ⟨T, hGT, hT, hTc⟩ := Upper.card_fill G hG (max G.card N₀) (le_max_left _ _)
  have hd : disp T ≤ A / R ^ 2 := by
    refine csSup_le ⟨0, 0, 0, 0, 0, ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, fun p _ hp => ?_⟩, by simp⟩ ?_
    · linarith [hp.1, hp.2.1]
    · rintro B ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
      have := h (x + R * a) (x + R * b) (y + R * c) (y + R * d) (by nlinarith) (by nlinarith) (fun p hp hh => by
        obtain ⟨g1, g2, g3, g4⟩ := hh
        have r1 : 0 ≤ R * a := by positivity
        have r2 : R * b ≤ R := mul_le_of_le_one_right hR0.le h3
        have r3 : 0 ≤ R * c := by positivity
        have r4 : R * d ≤ R := mul_le_of_le_one_right hR0.le h6
        have pF := hF p hp (by linarith) (by linarith) (by linarith) (by linarith)
        refine h7 ((p.1 - x) / R, (p.2 - y) / R) (hGT (mem_image.2 ⟨p, mem_filter.2 ⟨pF, ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩, rfl⟩)) ⟨?_, ?_, ?_, ?_⟩
        · rw [lt_div_iff₀ hR0]; linarith
        · rw [div_lt_iff₀ hR0]; linarith
        · rw [lt_div_iff₀ hR0]; linarith
        · rw [div_lt_iff₀ hR0]; linarith)
      rw [le_div_iff₀ (by positivity)]
      linarith
  have h1 := (hN _ (le_max_right G.card N₀) T hT hTc).trans hd
  have hM : (0:ℝ) < (max G.card N₀ : ℕ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_pos (h01.trans (le_max_right _ _)))
  rw [div_le_div_iff₀ hM (by positivity)] at h1
  rcases le_total G.card N₀ with h2 | h2
  · rw [max_eq_right h2] at h1; linarith
  · rw [max_eq_left h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hGF) hA)

/-- The set `F + ℤ u + ℤ v`. -/
def Per28 (F : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ f ∈ F, ∃ m n : ℤ, z = (f.1 + m * u.1 + n * v.1, f.2 + m * u.2 + n * v.2)}

/-- Area count: finitely many lattice translates of `f` in a square of side `R`. -/
lemma lattice_count28 {u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) (f : ℝ × ℝ) {R : ℝ} (hR : 0 < R) (I : Finset (ℤ × ℤ))
    (hI : ∀ i ∈ I, (0 ≤ f.1 + i.1 * u.1 + i.2 * v.1 ∧ f.1 + i.1 * u.1 + i.2 * v.1 ≤ R) ∧
      0 ≤ f.2 + i.1 * u.2 + i.2 * v.2 ∧ f.2 + i.1 * u.2 + i.2 * v.2 ≤ R) :
    |u.1 * v.2 - u.2 * v.1| * I.card ≤ (R + 2 * (|u.1| + |u.2| + |v.1| + |v.2|)) ^ 2 := by
  classical
  set M := |u.1| + |u.2| + |v.1| + |v.2| with hM
  have a1 := abs_nonneg u.1
  have a2 := abs_nonneg u.2
  have a3 := abs_nonneg v.1
  have a4 := abs_nonneg v.2
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u.1, v.1; u.2, v.2]
  have hL : ∀ z : ℝ × ℝ, L z = (u.1 * z.1 + v.1 * z.2, u.2 * z.1 + v.2 * z.2) := fun z => by
    simp only [L]; rw [Matrix.toLin_finTwoProd_apply]
  have hdet : LinearMap.det L = u.1 * v.2 - u.2 * v.1 := by
    simp only [L]; rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; ring
  let C : ℤ × ℤ → Set (ℝ × ℝ) := fun i => Set.Ico (i.1:ℝ) (i.1 + 1) ×ˢ Set.Ico (i.2:ℝ) (i.2 + 1)
  let S : Set (ℝ × ℝ) := ⋃ i ∈ I, C i
  have hC : ∀ i, volume (C i) = 1 := by
    intro i
    simp only [C]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    simp
  have hS : volume S = I.card := by
    have hdis : (I : Set (ℤ × ℤ)).PairwiseDisjoint C := by
      intro i _ j _ hij
      refine Set.disjoint_left.2 (fun z hz hz' => hij ?_)
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := hz'
      have e1 : ⌊z.1⌋ = i.1 := Int.floor_eq_iff.2 ⟨h1, h2⟩
      have e2 : ⌊z.1⌋ = j.1 := Int.floor_eq_iff.2 ⟨h1', h2'⟩
      have e3 : ⌊z.2⌋ = i.2 := Int.floor_eq_iff.2 ⟨h3, h4⟩
      have e4 : ⌊z.2⌋ = j.2 := Int.floor_eq_iff.2 ⟨h3', h4'⟩
      exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)
    simp only [S]
    rw [measure_biUnion_finset hdis (fun i _ => measurableSet_Ico.prod measurableSet_Ico), sum_congr rfl (fun i _ => hC i)]
    simp
  have himg : volume (L '' S) = ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| * I.card := by
    rw [Measure.addHaar_image_linearMap, hdet, hS]
  have sub : L '' S ⊆ Set.Icc (-f.1 - M) (R - f.1 + M) ×ˢ Set.Icc (-f.2 - M) (R - f.2 + M) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hI i hi
    have t : ∀ c r : ℝ, 0 ≤ r → r ≤ 1 → -|c| ≤ c * r ∧ c * r ≤ |c| := by
      intro c r r0 r1
      have : |c * r| ≤ |c| := by rw [abs_mul, abs_of_nonneg r0]; exact mul_le_of_le_one_right (abs_nonneg c) r1
      exact abs_le.1 this
    have p1 : 0 ≤ z.1 - i.1 := by linarith
    have p2 : z.1 - i.1 ≤ 1 := by linarith
    have p3 : 0 ≤ z.2 - i.2 := by linarith
    have p4 : z.2 - i.2 ≤ 1 := by linarith
    have q1 := t u.1 _ p1 p2
    have q2 := t u.2 _ p1 p2
    have q3 := t v.1 _ p3 p4
    have q4 := t v.2 _ p3 p4
    rw [hL]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have hv := measure_mono (μ := volume) sub
  have hM0 : 0 ≤ M := by positivity
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (by
      apply mul_nonneg <;> linarith)] at hv
  linarith

/-- **Periodic sets.** For every lattice `ℤu + ℤv` and every finite `F`: covolume times `φ³/√5` is at most
the number of points times the largest empty box of the plane. No error term. -/
theorem periodic28 {F : Finset (ℝ × ℝ)} {u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) {A : ℝ}
    (h : BoxesLe28 (Per28 F u v) A) : Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| ≤ A * F.card := by
  classical
  have hA : 0 ≤ A := by simpa using h 0 0 0 0 le_rfl le_rfl (fun p _ hp => by linarith [hp.1, hp.2.1])
  set Δ := |u.1 * v.2 - u.2 * v.1| with hΔ
  have Δ0 : 0 < Δ := abs_pos.2 hD
  set M := |u.1| + |u.2| + |v.1| + |v.2| with hM
  -- the points in the square `[0,R]²`
  have cnt : ∀ R : ℝ, 0 < R → ∃ G : Finset (ℝ × ℝ), CoversSq28 (Per28 F u v) G 0 0 R ∧ Δ * G.card ≤ F.card * (R + 2 * M) ^ 2 := by
    intro R hR
    let J : ℝ × ℝ → Set (ℤ × ℤ) := fun f => {i | (0 ≤ f.1 + i.1 * u.1 + i.2 * v.1 ∧ f.1 + i.1 * u.1 + i.2 * v.1 ≤ R) ∧
      0 ≤ f.2 + i.1 * u.2 + i.2 * v.2 ∧ f.2 + i.1 * u.2 + i.2 * v.2 ≤ R}
    have hJ : ∀ f, (J f).Finite := by
      intro f
      by_contra hinf
      obtain ⟨n, hn⟩ := exists_nat_gt ((R + 2 * M) ^ 2 / Δ)
      obtain ⟨I, hI1, hI2⟩ := Set.Infinite.exists_subset_card_eq hinf n
      have := lattice_count28 hD f hR I (fun i hi => hI1 hi)
      rw [hI2] at this
      rw [div_lt_iff₀ Δ0] at hn
      linarith
    refine ⟨F.biUnion (fun f => (hJ f).toFinset.image (fun i => (f.1 + i.1 * u.1 + i.2 * v.1, f.2 + i.1 * u.2 + i.2 * v.2))), ?_, ?_⟩
    · rintro p ⟨f, hf, m, n, rfl⟩ h1 h2 h3 h4
      rw [zero_add] at h2 h4
      exact mem_biUnion.2 ⟨f, hf, mem_image.2 ⟨(m, n), (hJ f).mem_toFinset.2 ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩⟩
    · have h1 : ((F.biUnion (fun f => (hJ f).toFinset.image (fun i => (f.1 + i.1 * u.1 + i.2 * v.1, f.2 + i.1 * u.2 + i.2 * v.2)))).card : ℝ)
          ≤ ∑ f ∈ F, ((hJ f).toFinset.card : ℝ) := by
        exact_mod_cast card_biUnion_le.trans (sum_le_sum (fun f _ => card_image_le))
      calc _ ≤ Δ * ∑ f ∈ F, ((hJ f).toFinset.card : ℝ) := mul_le_mul_of_nonneg_left h1 Δ0.le
        _ = ∑ f ∈ F, Δ * ((hJ f).toFinset.card : ℝ) := by rw [mul_sum]
        _ ≤ ∑ _f ∈ F, (R + 2 * M) ^ 2 := sum_le_sum (fun f _ => lattice_count28 hD f hR _ (fun i hi => (hJ f).mem_toFinset.1 hi))
        _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨R₀, hR₀, hp⟩ := plane28 h (div_pos hε Δ0)
  have lim : Tendsto (fun R : ℝ => A * F.card * (1 + 2 * M / R) ^ 2) atTop (𝓝 (A * F.card * (1 + 0) ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2).const_mul _
  have key : (Real.goldenRatio ^ 3 / √5 - ε / Δ) * Δ ≤ A * F.card * (1 + 0) ^ 2 := by
    refine ge_of_tendsto lim (eventually_atTop.2 ⟨R₀, fun R hR => ?_⟩)
    have hR0 : 0 < R := hR₀.trans_le hR
    obtain ⟨G, g1, g2⟩ := cnt R hR0
    have g3 := hp R hR 0 0 G g1
    have e : A * F.card * (1 + 2 * M / R) ^ 2 = A * (F.card * (R + 2 * M) ^ 2) / R ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    calc _ = Δ * ((Real.goldenRatio ^ 3 / √5 - ε / Δ) * R ^ 2) := by ring
      _ ≤ Δ * (A * G.card) := mul_le_mul_of_nonneg_left g3 Δ0.le
      _ = A * (Δ * G.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 hA
  have e : (Real.goldenRatio ^ 3 / √5 - ε / Δ) * Δ = Real.goldenRatio ^ 3 / √5 * Δ - ε := by field_simp
  rw [e] at key
  linarith

/-- **Sharp.** Some lattice (in the proof: the golden lattice), one point per cell: all empty boxes have area `≤ A`, and equality holds in `periodic28`. -/
theorem golden_sharp28 : ∃ (u v : ℝ × ℝ) (A : ℝ), u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ BoxesLe28 (Per28 {(0, 0)} u v) A ∧
    Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| = A * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ) := by
  have hs := Upper.s_pos
  have e : (1:ℝ) * Upper.ψ - 1 * Upper.φ = -Upper.s := by linarith [Upper.φ_sub_ψ]
  refine ⟨(1, 1), (Upper.φ, Upper.ψ), 2 + Upper.s, ?_, ?_, ?_⟩
  · simp only; rw [e]; exact neg_ne_zero.2 hs.ne'
  · intro a b c d hab hcd hfree
    by_contra hcon
    push Not at hcon
    have hw : 0 < b - a := by
      rcases hab.lt_or_eq with h | h
      · linarith
      · rw [h] at hcon; linarith
    obtain ⟨x, y, ⟨m, n, hx, hy⟩, h1, h2, h3, h4⟩ := Upper.lattice_point a c (b - a) (d - c) hw hcon
    refine hfree (x, y) ⟨(0, 0), mem_singleton_self _, m, n, ?_⟩ ⟨h1, by simp only; linarith, h3, by simp only; linarith⟩
    rw [hx, hy]; simp
  · simp only
    rw [e, abs_neg, abs_of_pos hs, ← gold_const27, card_singleton, Nat.cast_one, mul_one]
    unfold Upper.s
    rw [div_mul_cancel₀]
    exact (show (0:ℝ) < √5 from hs).ne'

/-- Every box without a point of the golden lattice `{(m + nφ, m + n(1-φ))}` has area at most `φ³`, and with `A = φ³`
equality holds in `periodic_sets` for this lattice and `F = {0}`. -/
theorem golden_lattice_sharp :
    BoxesLe28 (Per28 {(0, 0)} (1, 1) (Real.goldenRatio, 1 - Real.goldenRatio)) (Real.goldenRatio ^ 3) ∧
    Real.goldenRatio ^ 3 / √5 * |1 * (1 - Real.goldenRatio) - 1 * Real.goldenRatio| =
      Real.goldenRatio ^ 3 * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ) := by
  have s0 : (0:ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hg : Real.goldenRatio = (1 + √5) / 2 := rfl
  have h3 : Real.goldenRatio ^ 3 = 2 + √5 := by rw [hg]; linear_combination ((3 + √5) / 8) * h5
  constructor
  · intro a b c d hab hcd hfree
    by_contra hcon
    push Not at hcon
    rw [h3] at hcon
    have hw : 0 < b - a := by
      rcases hab.lt_or_eq with h | h
      · linarith
      · rw [h] at hcon; linarith
    obtain ⟨x, y, ⟨m, n, hx, hy⟩, h1, h2, k3, h4⟩ := Upper.lattice_point a c (b - a) (d - c) hw hcon
    refine hfree (x, y) ⟨(0, 0), Finset.mem_singleton_self _, m, n, ?_⟩ ⟨h1, by simp only; linarith, k3, by simp only; linarith⟩
    have e : (1 - Real.goldenRatio) = Upper.ψ := by
      have : Upper.ψ = (1 - √5) / 2 := rfl
      rw [this, hg]; ring
    rw [hx, hy, e]; simp [show Upper.φ = Real.goldenRatio from rfl]
  · have e : (1:ℝ) * (1 - Real.goldenRatio) - 1 * Real.goldenRatio = -√5 := by rw [hg]; ring
    rw [e, abs_neg, abs_of_pos s0, Finset.card_singleton, Nat.cast_one, mul_one, div_mul_cancel₀ _ s0.ne']

end Dispersion
