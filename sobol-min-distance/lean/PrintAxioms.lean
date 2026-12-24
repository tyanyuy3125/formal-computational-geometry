/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep

/-! Run with `lake env lean PrintAxioms.lean`.  Each line must list only `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms SobolMinDistance.existsUnique_isSobol
#print axioms SobolMinDistance.update_iff_candidate
#print axioms SobolMinDistance.candidate_strict
#print axioms SobolMinDistance.minDist_isLeast
#print axioms SobolMinDistance.minDist_drop_iff
#print axioms SobolMinDistance.tie_three_five
#print axioms SobolMinDistance.minDist_eq
#print axioms SobolMinDistance.exists_row
#print axioms SobolMinDistance.sepRadius_bounds
#print axioms SobolMinDistance.limsup_sepRadius
#print axioms SobolMinDistance.liminf_sepRadius
#print axioms SobolMinDistance.liminf_mul_sepRadius
#print axioms SobolMinDistance.exponent_limits
#print axioms SobolMinDistance.sepRadius_two_pow
#print axioms SobolMinDistance.isCandidate_iff_family
#print axioms SobolMinDistance.Row.cases_tableRow
#print axioms SobolMinDistance.TableRow.opening
#print axioms SobolMinDistance.TableRow.closing
#print axioms SobolMinDistance.TableRow.eq_closing
#print axioms SobolMinDistance.Row.unique
#print axioms SobolMinDistance.existsUnique_row
#print axioms SobolMinDistance.numDrops_blockEnd
#print axioms SobolMinDistance.abs_numDrops_sub_le
#print axioms SobolMinDistance.numDrops_isBigO
