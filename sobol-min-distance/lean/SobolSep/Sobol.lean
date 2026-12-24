/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Pairs

/-! # The two-dimensional Sobol' sequence as points of `ℝ × ℝ`

The metric is the maximum metric. The distance of two points with indices below `2^m` is an integer
`D m p q` divided by `2^m`. The definition is K. Suzuki's, arXiv 2508.14803, Definition 2.1.
It is formula (1.1) of the paper, and `dist_eq` is formula (3.2). -/
namespace SobolSep
open Finset

/-- `phi m u = u 0 / 2 + u 1 / 4 + … + u (m-1) / 2^m` (Suzuki's `ϕ`, digits indexed from 0). -/
noncomputable def phi (m : ℕ) (u : ℕ → ZMod 2) : ℝ :=
  ∑ i ∈ range m, ((u i).val : ℝ) / 2^(i+1)

/-- The two-dimensional Sobol' sequence, Suzuki's Definition 2.1, with `m = Nat.size n`
(the number of binary digits of `n`). See `sobol_eq` for independence of `m`. -/
noncomputable def sobol (n : ℕ) : ℝ × ℝ :=
  (phi n.size (dig n), phi n.size (pas n.size (dig n)))

lemma phi_eq_val (m u) : phi m u = (val m u : ℝ) / 2^m := by
  induction m with
  | zero => simp [phi, val]
  | succ m ih =>
    rw [phi, sum_range_succ, ← phi, ih, val_succ]
    push_cast
    field_simp
    ring

lemma phi_ext {m n : ℕ} {u : ℕ → ZMod 2} (h : n ≤ m) (h0 : ∀ i, n ≤ i → u i = 0) :
    phi m u = phi n u := by
  symm
  apply sum_subset (range_mono h)
  intro j _ hj'
  rw [h0 j (by simpa using hj')]; simp

/-- Definition 2.1 for any number `m` of digits with `n < 2^m`. -/
theorem sobol_eq {m n : ℕ} (h : n < 2^m) : sobol n = (phi m (dig n), phi m (pas m (dig n))) := by
  have hs : n.size ≤ m := Nat.size_le.mpr h
  have hd : ∀ i, n.size ≤ i → dig n i = 0 := fun i hi => dig_big (Nat.lt_size_self n) hi
  have hp : pas m (dig n) = pas n.size (dig n) := by
    funext i; exact pas_ext hs (fun i hi _ => hd i hi) i
  unfold sobol
  rw [hp, phi_ext hs hd, phi_ext hs (fun i hi => pas_big _ hi)]

/-- distance scaled by `2^m`, a natural number -/
def D (m p q : ℕ) : ℕ :=
  max (Nat.dist (val m (dig p)) (val m (dig q)))
      (Nat.dist (val m (pas m (dig p))) (val m (pas m (dig q))))

lemma natdist_real (a b : ℕ) : ((Nat.dist a b : ℕ) : ℝ) = |(a:ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- `dist` on `ℝ × ℝ` is the sup distance. -/
theorem dist_eq {m p q : ℕ} (hp : p < 2^m) (hq : q < 2^m) :
    dist (sobol p) (sobol q) = (D m p q : ℝ) / 2^m := by
  have h2 : (0:ℝ) < 2^m := by positivity
  rw [sobol_eq hp, sobol_eq hq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [phi_eq_val, ← sub_div, abs_div, abs_of_pos h2, D]
  rw [Nat.cast_max, natdist_real, natdist_real, max_div_div_right h2.le]

lemma near_iff {m c p q : ℕ} : Near m c p q ↔ D m p q < c := by
  unfold Near D Nat.dist; omega

/-- lower bound from a failed `Near` -/
lemma dist_ge {m c p q : ℕ} (hp : p < 2^m) (hq : q < 2^m) (h : ¬ Near m c p q) :
    (c:ℝ) / 2^m ≤ dist (sobol p) (sobol q) := by
  rw [near_iff, not_lt] at h
  rw [dist_eq hp hq]
  have : (c:ℝ) ≤ D m p q := by exact_mod_cast h
  gcongr

lemma dist_of {m c p q : ℕ} (hp : p < 2^m) (hq : q < 2^m) (h : D m p q = c) :
    dist (sobol p) (sobol q) = (c:ℝ) / 2^m := by rw [dist_eq hp hq, h]

end SobolSep
