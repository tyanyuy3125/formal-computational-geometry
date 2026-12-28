/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Fekete
import Dispersion.Upper

/-!
# The golden upper bound for EVERY `N`

`(N + 1) * minDisp N ≤ (2 + √5)/√5 = 1.894427…` for every natural number `N`, without a threshold.
Proof: the asymptotic upper bound of `Upper` (golden lattice) and the stacking inequality of `Fekete`
(`finite_le_of_eventually`: every asymptotic upper bound holds, in the form `(N + 1) * minDisp N`, for every `N`).
-/

namespace Dispersion

/-- **Upper bound for every `N`.** For every `N` there are (for every `ε`) `N` points of the unit square whose largest
empty box has area at most `((2 + √5)/√5) / (N + 1) + ε`; in terms of `minDisp`: -/
theorem minDisp_upper_all (N : ℕ) :
    ((N : ℝ) + 1) * minDisp N ≤ (2 + Real.sqrt 5) / Real.sqrt 5 := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  exact finite_le_of_eventually (Upper.minDisp_upper_asymptotic ε hε) N

/-- The same as a bound for `minDisp N` itself. -/
theorem minDisp_le_golden (N : ℕ) :
    minDisp N ≤ (2 + Real.sqrt 5) / Real.sqrt 5 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hN, mul_comm]
  exact minDisp_upper_all N

/-- Decimal form: `(N + 1) * minDisp N ≤ 1.8945` for every `N`. -/
theorem minDisp_upper_all_decimal (N : ℕ) : ((N : ℝ) + 1) * minDisp N ≤ 1.8945 := by
  refine (minDisp_upper_all N).trans ?_
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlow : (2.2360 : ℝ) < Real.sqrt 5 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  rw [div_le_iff₀ h5]
  nlinarith

end Dispersion
