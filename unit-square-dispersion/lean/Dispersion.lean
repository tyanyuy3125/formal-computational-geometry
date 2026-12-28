/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Defs
import Dispersion.Pair27
import Dispersion.PairInt27
import Dispersion.Sweep27
import Dispersion.Core27
import Dispersion.Fekete
import Dispersion.Upper
import Dispersion.UpperAll
import Dispersion.Final27
import Dispersion.Plane28
import Dispersion.PlaneUniform
import Dispersion.GoldenSets
import Dispersion.Statement

/-!
# The largest empty axis-parallel box among `N` points of the unit square

* `Dispersion.Statement`: the main theorems.
* `Dispersion.Defs`: empty boxes, `disp`, `minDisp`.
* `Dispersion.Pair27`, `Dispersion.PairInt27`: the inequality for one pair of neighbours, and its integral over the strip heights.
* `Dispersion.Sweep27`, `Dispersion.Core27`: pairs of neighbours in a sliding strip, and the finite inequality for generic sets.
* `Dispersion.Upper`, `Dispersion.Fekete`, `Dispersion.UpperAll`: the upper bound from the golden lattice.
* `Dispersion.Final27`: the limit of `N * minDisp N`.
* `Dispersion.Plane28`, `Dispersion.PlaneUniform`: sets in the plane and periodic sets.
* `Dispersion.GoldenSets`: sets of exactly `N` points of the golden lattice.
-/
