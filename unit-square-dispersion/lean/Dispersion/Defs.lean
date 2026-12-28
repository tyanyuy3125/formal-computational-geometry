/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Dispersion of planar point sets: definitions

`disp P` is the area of the largest open axis-parallel box inside the unit square that contains no point of `P`;
`minDisp N` is its minimum (infimum) over all sets of `N` points of the unit square.
-/

open Finset

namespace Dispersion

/-- `(a,b) × (c,d)` is a box inside the unit square without a point of `P`. -/
def EmptyBox (P : Finset (ℝ × ℝ)) (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
    ∀ p ∈ P, ¬ (a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)

/-- Areas of the empty boxes of `P`. -/
def emptyAreas (P : Finset (ℝ × ℝ)) : Set ℝ :=
  {A | ∃ a b c d, EmptyBox P a b c d ∧ A = (b - a) * (d - c)}

/-- Largest area of an empty box. -/
noncomputable def disp (P : Finset (ℝ × ℝ)) : ℝ := sSup (emptyAreas P)

/-- `P` lies in the closed unit square. -/
def InSquare (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

/-- Smallest possible dispersion of `N` points of the unit square. -/
noncomputable def minDisp (N : ℕ) : ℝ :=
  sInf {A | ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N ∧ A = disp P}

lemma emptyAreas_bddAbove (P : Finset (ℝ × ℝ)) : BddAbove (emptyAreas P) := by
  refine ⟨1, ?_⟩
  rintro A ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6, -⟩, rfl⟩
  nlinarith

lemma area_le_disp {P : Finset (ℝ × ℝ)} {a b c d : ℝ} (h : EmptyBox P a b c d) :
    (b - a) * (d - c) ≤ disp P :=
  le_csSup (emptyAreas_bddAbove P) ⟨a, b, c, d, h, rfl⟩

lemma disp_nonneg (P : Finset (ℝ × ℝ)) : 0 ≤ disp P := by
  have h : EmptyBox P 0 0 0 0 := by
    refine ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩
    rintro p - ⟨h1, h2, -⟩
    linarith
  simpa using area_le_disp h

/-- There are `N` points in the unit square, so `minDisp N` is not an infimum over the empty set. -/
lemma exists_config (N : ℕ) : ∃ P : Finset (ℝ × ℝ), InSquare P ∧ P.card = N := by
  refine ⟨(range N).image (fun i : ℕ => ((1 : ℝ) / (i + 1), (0 : ℝ))), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    refine ⟨by positivity, ?_, le_rfl, zero_le_one⟩
    show (1 : ℝ) / (i + 1) ≤ 1
    rw [div_le_one this]
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · rw [card_image_of_injective, card_range]
    intro i j hij
    have h := (Prod.mk.inj hij).1
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hi.ne' hj.ne'] at h
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this

end Dispersion
