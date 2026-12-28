/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Plane28

/-! Sets in the whole plane, with a side length `R₀` that depends on `A` and `ε` only and not on the set.
The proof is that of `plane28` with the quantifiers in the stronger order. -/

open Finset Filter Topology MeasureTheory

namespace Dispersion

/-- **Sets in the plane, uniform form.** For all real `A` and `ε > 0` there is one `R₀ > 0` that serves every set `P` all of whose
empty boxes have area `≤ A`: every closed axis-parallel square of side `R ≥ R₀` holds at least `(φ³/√5 - ε) R² / A` points. -/
theorem plane_uniform (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ P : Set (ℝ × ℝ), BoxesLe28 P A → ∀ R ≥ R₀, ∀ x y : ℝ, ∀ F : Finset (ℝ × ℝ), CoversSq28 P F x y R →
      (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ A * F.card := by
  classical
  rcases lt_or_ge A 0 with hA' | hA
  · -- no set satisfies the hypothesis: the degenerate box has area 0
    refine ⟨1, one_pos, fun P h => ?_⟩
    have h0 : 0 ≤ A := by simpa using h 0 0 0 0 le_rfl le_rfl (fun p _ hp => by linarith [hp.1, hp.2.1])
    linarith
  rcases le_or_gt (Real.goldenRatio ^ 3 / √5 - ε) 0 with hc | hc
  · refine ⟨1, one_pos, fun P _ R _ x y F _ => ?_⟩
    have h1 : (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg R)
    exact h1.trans (by positivity)
  obtain ⟨N₁, hN₁⟩ := all_sets27 hε
  obtain ⟨N₀, h01, hN⟩ : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ P : Finset (ℝ × ℝ), InSquare P → P.card = N →
      (Real.goldenRatio ^ 3 / √5 - ε) / N ≤ disp P :=
    ⟨max N₁ 1, le_max_right _ _, fun N h => hN₁ N ((le_max_left _ _).trans h)⟩
  set κ := Real.goldenRatio ^ 3 / √5 - ε with hκ
  have hq : 0 ≤ A * N₀ / κ := by positivity
  refine ⟨A * N₀ / κ + 1, by linarith, fun P h R hR x y F hF => ?_⟩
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

/-- `plane28` is the special case in which `R₀` is chosen after `P`. -/
theorem plane28_of_uniform {P : Set (ℝ × ℝ)} {A : ℝ} (h : BoxesLe28 P A) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x y : ℝ, ∀ F : Finset (ℝ × ℝ), CoversSq28 P F x y R →
      (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ A * F.card := by
  obtain ⟨R₀, h0, hP⟩ := plane_uniform A hε
  exact ⟨R₀, h0, hP P h⟩

end Dispersion
