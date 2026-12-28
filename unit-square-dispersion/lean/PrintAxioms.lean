/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion

/-! Run with `lake env lean PrintAxioms.lean`. Each line must list only `propext`, `Classical.choice`
and `Quot.sound`. -/

#print axioms Dispersion.dispersion_constant
#print axioms Dispersion.golden_sets_exist
#print axioms Dispersion.golden_sets_optimal
#print axioms Dispersion.plane_sets
#print axioms Dispersion.periodic_sets
#print axioms Dispersion.periodic_sets_sharp
#print axioms Dispersion.periodic_sets_golden
#print axioms Dispersion.golden_lattice_sharp
#print axioms Dispersion.golden_exists_sqrt2
