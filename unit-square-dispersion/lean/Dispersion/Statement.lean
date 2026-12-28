/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.GoldenSets

/-!
# Main statements: the constant of the planar dispersion is `φ³/√5`

`minDisp N` is the infimum, over all sets of `N` points of the closed unit square, of the area of the largest open
axis-parallel box in the square without a point of the set (`Dispersion.Defs`). `φ` is `Real.goldenRatio`.

* `dispersion_constant`: `N * minDisp N` converges to `φ³/√5`.
* `golden_sets_exist`: for every `N` some open axis-parallel square contains exactly `N` points of the golden lattice.
* `golden_sets_optimal`: for the points of the golden lattice in such a square, scaled to the unit square, `N * disp`
  differs from `φ³/√5` by at most `ε` for all large `N`, uniformly in the position of the square.
* `plane_sets`: a set of the plane whose empty boxes have area at most `A` has at least `(φ³/√5 - ε) R² / A` points in
  every closed axis-parallel square of side `R ≥ R₀`, where `R₀` depends on `A` and `ε` only.
* `periodic_sets`: for a finite union of translates of a lattice, `φ³/√5` times the covolume is at most `A` times the
  number of translates.
* `periodic_sets_sharp`: some lattice, with one translate, gives equality.
* `periodic_sets_golden`: the golden lattice, with one translate and `A = φ³`, gives equality.
-/

open Filter Topology

namespace Dispersion

/-- `N * minDisp N` converges to `φ³/√5`. -/
theorem dispersion_constant :
    Tendsto (fun N : ℕ => (N : ℝ) * minDisp N) atTop (𝓝 (Real.goldenRatio ^ 3 / √5)) :=
  gold_const27 ▸ minDisp_tendsto27

/-- For some real `t` and every `N`, some square `(t, t+R) × (0, R)` contains exactly `N` points of the golden lattice. -/
theorem golden_sets_exist :
    ∃ t : ℝ, ∀ N : ℕ, ∃ R : ℝ, 0 < R ∧ ∃ P : Finset (ℝ × ℝ), GoldenIn t 0 R P ∧ P.card = N :=
  golden_exists

/-- The golden lattice points in a square with exactly `N` of them, scaled to the unit square, are asymptotically optimal. -/
theorem golden_sets_optimal {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y R : ℝ, 0 < R → ∀ P : Finset (ℝ × ℝ), GoldenIn x y R P →
      P.card = N → |(N : ℝ) * disp P - Real.goldenRatio ^ 3 / √5| ≤ ε :=
  golden_optimal hε

/-- Sets in the plane: `R₀` depends on `A` and `ε` only. -/
theorem plane_sets (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ P : Set (ℝ × ℝ), BoxesLe28 P A → ∀ R ≥ R₀, ∀ x y : ℝ, ∀ F : Finset (ℝ × ℝ),
      CoversSq28 P F x y R → (Real.goldenRatio ^ 3 / √5 - ε) * R ^ 2 ≤ A * F.card :=
  plane_uniform A hε

/-- Finite unions of translates of the lattice `ℤu + ℤv`. -/
theorem periodic_sets {F : Finset (ℝ × ℝ)} {u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) {A : ℝ}
    (h : BoxesLe28 (Per28 F u v) A) :
    Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| ≤ A * F.card :=
  periodic28 hD h

/-- Equality holds in `periodic_sets` for some lattice and one translate. -/
theorem periodic_sets_sharp :
    ∃ (u v : ℝ × ℝ) (A : ℝ), u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ BoxesLe28 (Per28 {(0, 0)} u v) A ∧
      Real.goldenRatio ^ 3 / √5 * |u.1 * v.2 - u.2 * v.1| = A * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ) :=
  golden_sharp28

/-- Every box without a point of the golden lattice `{(m + nφ, m + n(1-φ))}` has area at most `φ³`, and with `A = φ³`
equality holds in `periodic_sets` for this lattice and `F = {0}`. -/
theorem periodic_sets_golden :
    BoxesLe28 (Per28 {(0, 0)} (1, 1) (Real.goldenRatio, 1 - Real.goldenRatio)) (Real.goldenRatio ^ 3) ∧
    Real.goldenRatio ^ 3 / √5 * |1 * (1 - Real.goldenRatio) - 1 * Real.goldenRatio| =
      Real.goldenRatio ^ 3 * (({(0, 0)} : Finset (ℝ × ℝ)).card : ℝ) :=
  golden_lattice_sharp

end Dispersion
