/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Statement

/-! # The complete Table 1 and Proposition 2.1

`TableRow lo hi d o c` is one of the rows (a)-(e) of Table 1 of the paper with all its columns: the
range `lo..hi`, the value `d`, the opening candidate `o` and the closing candidate `c`. This file
proves the properties of the two candidates, Proposition 2.1 of the paper, and that every `N ≥ 2`
lies in exactly one row. The paper calls such a row with fixed parameters a range, its opening
candidate the initial candidate and its closing candidate the final candidate. -/
namespace SobolMinDistance

/-- The candidate (i)_v. -/
def candI (v : ℕ) : ℕ × ℕ := (1, 2 ^ (2 ^ v - 1) + 1)

/-- The candidate (ii)_v. -/
def candII (v : ℕ) : ℕ × ℕ := (2 ^ (2 ^ (v - 1) - 1), 2 ^ (2 ^ v - 1) - 2 ^ 2 ^ (v - 1))

/-- The candidate (iii)_v. -/
def candIII (v : ℕ) : ℕ × ℕ := (2 ^ (2 ^ v + 1) - 8, 2 ^ (2 ^ v + 1) + 4)

/-- The candidate (iv)_{v,w}. -/
def candIV (v w : ℕ) : ℕ × ℕ :=
  (2 ^ (2 ^ v + 2 ^ w - 1) + 2 ^ (2 ^ v - 1), 2 ^ (2 ^ v + 2 ^ w) - 2 ^ 2 ^ v)

/-- The candidates are the pairs of the four families, `v ≥ 2` in (i)-(iii), `v > w ≥ 1` in (iv). -/
theorem isCandidate_iff_family (c : ℕ × ℕ) : IsCandidate c.1 c.2 ↔
    (∃ v, 2 ≤ v ∧ (c = candI v ∨ c = candII v ∨ c = candIII v)) ∨
      ∃ v w, 1 ≤ w ∧ w < v ∧ c = candIV v w := by
  obtain ⟨p, q⟩ := c
  simp only [IsCandidate, candI, candII, candIII, candIV, Prod.mk.injEq]
  constructor
  · rintro ⟨v, w, h1, h2, h | h | h | h⟩
    · exact .inl ⟨v, by omega, .inl h⟩
    · exact .inl ⟨v, by omega, .inr (.inl h)⟩
    · exact .inl ⟨v, by omega, .inr (.inr h)⟩
    · exact .inr ⟨v, w, h1, h2, h⟩
  · rintro (⟨v, hv, h | h | h⟩ | ⟨v, w, h1, h2, h⟩)
    · exact ⟨v, 1, le_rfl, by omega, .inl h⟩
    · exact ⟨v, 1, le_rfl, by omega, .inr (.inl h)⟩
    · exact ⟨v, 1, le_rfl, by omega, .inr (.inr (.inl h))⟩
    · exact ⟨v, w, h1, h2, .inr (.inr (.inr h))⟩

/-- The larger index of a candidate is at least 4. -/
lemma IsCandidate.four_le {p q : ℕ} (h : IsCandidate p q) : 4 ≤ q := by
  obtain ⟨v, w, h1, h2, h⟩ := h
  have hV : 4 ≤ 2 ^ v := SobolSep.four_le (by omega)
  have hX : 2 ^ 4 ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hV
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : 2 ^ 3 ≤ 2 ^ (2 ^ v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have e : 2 ^ (u + 1) = 2 ^ u + 2 ^ u := by ring
    have a : 2 ^ (2 ^ u + 1) ≤ 2 ^ (2 ^ (u + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have b : 2 ^ 2 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at a
    omega
  · omega
  · have a : 2 ^ (2 ^ v + 1) ≤ 2 ^ (2 ^ v + 2 ^ w) :=
      Nat.pow_le_pow_right (by norm_num) (by have : 0 < 2 ^ w := by positivity
                                             omega)
    rw [pow_succ] at a
    omega

/-- The rows (a)-(e) of Table 1 with the opening and the closing candidate. -/
inductive TableRow : ℕ → ℕ → ℝ → ℕ × ℕ → ℕ × ℕ → Prop
  | a (v : ℕ) (hv : 2 ≤ v) :
      TableRow (2 ^ (2 ^ v - 1) + 2) (2 ^ (2 ^ v + 1) + 4) (1 / 2 ^ 2 ^ v) (candI v) (candIII v)
  | b (v : ℕ) (hv : 2 ≤ v) :
      TableRow (2 ^ (2 ^ v + 1) + 5) (2 ^ (2 ^ v + 2) - 2 ^ 2 ^ v) (3 / 2 ^ (2 ^ v + 2))
        (candIII v) (candIV v 1)
  | c (v w : ℕ) (hw : 1 ≤ w) (hwv : w + 1 < v) :
      TableRow (2 ^ (2 ^ v + 2 ^ w) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ v + 2 ^ (w + 1)) - 2 ^ 2 ^ v)
        (2 / 2 ^ (2 ^ v + 2 ^ w)) (candIV v w) (candIV v (w + 1))
  | d (v : ℕ) (hv : 2 ≤ v) :
      TableRow (2 ^ (2 ^ v + 2 ^ (v - 1)) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ (v + 1) - 1) - 2 ^ 2 ^ v)
        (2 / 2 ^ (2 ^ v + 2 ^ (v - 1))) (candIV v (v - 1)) (candII (v + 1))
  | e (v : ℕ) (hv : 1 ≤ v) :
      TableRow (2 ^ (2 ^ (v + 1) - 1) - 2 ^ 2 ^ v + 1) (2 ^ (2 ^ (v + 1) - 1) + 1)
        (2 / 2 ^ 2 ^ (v + 1)) (candII (v + 1)) (candI (v + 1))

/-- Forgetting the candidates gives a row in the sense of `Row`. -/
theorem TableRow.row {lo hi : ℕ} {d : ℝ} {o c : ℕ × ℕ} (h : TableRow lo hi d o c) :
    Row lo hi d := by
  cases h with
  | a v hv => exact .a v hv
  | b v hv => exact .b v hv
  | c v w hw hwv => exact .c v w hw hwv
  | d v hv => exact .d v hv
  | e v hv => exact .e v hv

/-- Every row is one of the first two lines of the table or a row (a)-(e). -/
theorem Row.cases_tableRow {lo hi : ℕ} {d : ℝ} (h : Row lo hi d) :
    (lo = 2 ∧ hi = 2) ∨ (lo = 3 ∧ hi = 4) ∨ ∃ o c, TableRow lo hi d o c := by
  cases h with
  | two => exact .inl ⟨rfl, rfl⟩
  | three => exact .inr (.inl ⟨rfl, rfl⟩)
  | a v hv => exact .inr (.inr ⟨_, _, .a v hv⟩)
  | b v hv => exact .inr (.inr ⟨_, _, .b v hv⟩)
  | c v w hw hwv => exact .inr (.inr ⟨_, _, .c v w hw hwv⟩)
  | d v hv => exact .inr (.inr ⟨_, _, .d v hv⟩)
  | e v hv => exact .inr (.inr ⟨_, _, .e v hv⟩)

lemma TableRow.block {lo hi : ℕ} {d : ℝ} {o c : ℕ × ℕ} (h : TableRow lo hi d o c) :
    SobolSep.Block lo hi c.1 d ∧ c.2 = hi := by
  cases h with
  | a v hv => exact ⟨.i v hv, rfl⟩
  | b v hv => exact ⟨.iii v hv, rfl⟩
  | c v w hw hwv => exact ⟨.iv v w hw hwv, rfl⟩
  | d v hv =>
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    exact ⟨.iv' w (by omega), rfl⟩
  | e v hv => exact ⟨.ii v hv, rfl⟩

/-- The opening candidate has the larger index `lo - 1` and the distance `d`. -/
theorem TableRow.opening {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} {o c : ℕ × ℕ}
    (h : TableRow lo hi d o c) :
    IsCandidate o.1 o.2 ∧ o.2 + 1 = lo ∧ dist (x o.1) (x o.2) = d := by
  rw [hx.eq, isCandidate_iff_family]
  cases h with
  | a v hv => exact ⟨.inl ⟨v, hv, .inl rfl⟩, rfl, SobolSep.dist_i (by omega)⟩
  | b v hv => exact ⟨.inl ⟨v, hv, .inr (.inr rfl)⟩, rfl, SobolSep.dist_iii hv⟩
  | c v w hw hwv => exact ⟨.inr ⟨v, w, hw, by omega, rfl⟩, rfl, SobolSep.dist_iv (by omega)⟩
  | d v hv => exact ⟨.inr ⟨v, v - 1, by omega, by omega, rfl⟩, rfl, SobolSep.dist_iv (by omega)⟩
  | e v hv => exact ⟨.inl ⟨v + 1, by omega, .inr (.inl rfl)⟩, rfl, SobolSep.dist_ii hv⟩

/-- The closing candidate has the larger index `hi` and a distance less than `d`. -/
theorem TableRow.closing {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} {o c : ℕ × ℕ}
    (h : TableRow lo hi d o c) :
    IsCandidate c.1 c.2 ∧ c.2 = hi ∧ dist (x c.1) (x c.2) < d := by
  obtain ⟨b, e⟩ := h.block
  rw [hx.eq, isCandidate_iff, e]
  exact ⟨b.candidate, rfl, b.pc_lt.2⟩

/-- **Proposition 2.1 of the paper.** If `p < q ≤ N₁` in a row (a)-(e) and the points `x_p`, `x_q`
are closer than the value of this row, then `(p, q)` is the closing candidate of the row. -/
theorem TableRow.eq_closing {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} {o c : ℕ × ℕ}
    (h : TableRow lo hi d o c) {p q : ℕ} (hpq : p < q) (hq : q ≤ hi)
    (hd : dist (x p) (x q) < d) : (p, q) = c := by
  obtain ⟨b, e⟩ := h.block
  rw [hx.eq] at hd
  by_contra hne
  refine absurd (b.lower hpq hq fun ⟨h1, h2⟩ => hne ?_) (not_le.mpr hd)
  exact Prod.ext h1 (h2.trans e.symm)

/-- The minimum distance is smaller just after the last `N` of a row. -/
lemma Row.drop_after {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} (h : Row lo hi d) :
    minDist x (hi + 1) < minDist x hi := by
  rcases h.cases_tableRow with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨o, c, t⟩
  · rw [minDist_eq hx .two le_rfl le_rfl, minDist_eq hx .three le_rfl (by norm_num)]; norm_num
  · have hc : IsCandidate 2 4 := ⟨2, 1, by norm_num, by norm_num, .inr (.inl (by norm_num))⟩
    exact ((minDist_drop_iff hx (by norm_num) (by norm_num)).mpr hc).1
  · obtain ⟨hc, rfl, _⟩ := t.closing hx
    exact ((minDist_drop_iff hx hc.four_le (candidate_strict hx hc).1).mpr hc).1

/-- The minimum distance is larger just before the first `N` of a row. -/
lemma Row.drop_before {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} (h : Row lo hi d)
    (h2 : lo ≠ 2) : minDist x lo < minDist x (lo - 1) := by
  rcases h.cases_tableRow with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨o, c, t⟩
  · exact absurd rfl h2
  · exact (Row.two).drop_after hx
  · obtain ⟨hc, rfl, _⟩ := t.opening hx
    exact ((minDist_drop_iff hx hc.four_le (candidate_strict hx hc).1).mpr hc).1

lemma Row.two_le {lo hi : ℕ} {d : ℝ} (h : Row lo hi d) : 2 ≤ lo := by
  rcases h.cases_tableRow with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨o, c, t⟩
  · exact le_rfl
  · norm_num
  · obtain ⟨hc, rfl, _⟩ := t.opening isSobol_sobol
    have := hc.four_le
    omega

/-- Two rows with a common `N` are equal. -/
theorem Row.unique {lo hi lo' hi' N : ℕ} {d d' : ℝ} (h : Row lo hi d) (h' : Row lo' hi' d')
    (h1 : lo ≤ N) (h2 : N ≤ hi) (h1' : lo' ≤ N) (h2' : N ≤ hi') :
    lo = lo' ∧ hi = hi' ∧ d = d' := by
  have hx := isSobol_sobol
  have hd : d = d' := (minDist_eq hx h h1 h2).symm.trans (minDist_eq hx h' h1' h2')
  subst hd
  have key : ∀ {lo hi lo' hi' : ℕ}, Row lo hi d → Row lo' hi' d → lo ≤ N → N ≤ hi → lo' ≤ N →
      N ≤ hi' → hi' ≤ hi ∧ lo ≤ lo' := by
    intro lo hi lo' hi' h h' h1 h2 h1' h2'
    constructor
    · by_contra hlt
      have a := h.drop_after hx
      rw [minDist_eq hx h (h1.trans h2) le_rfl,
        minDist_eq hx h' (by omega) (by omega)] at a
      exact lt_irrefl _ a
    · by_contra hlt
      have := h'.two_le
      have a := h.drop_before hx (by omega)
      rw [minDist_eq hx h le_rfl (h1.trans h2),
        minDist_eq hx h' (by omega) (by omega)] at a
      exact lt_irrefl _ a
  have a := key h h' h1 h2 h1' h2'
  have b := key h' h h1' h2' h1 h2
  exact ⟨by omega, by omega, rfl⟩

/-- **Theorem 1.2 of the paper, coverage.** Every `N ≥ 2` lies in exactly one row of Table 1. -/
theorem existsUnique_row {N : ℕ} (hN : 2 ≤ N) :
    ∃! r : ℕ × ℕ × ℝ, Row r.1 r.2.1 r.2.2 ∧ r.1 ≤ N ∧ N ≤ r.2.1 := by
  obtain ⟨lo, hi, d, h, h1, h2⟩ := exists_row hN
  refine ⟨(lo, hi, d), ⟨h, h1, h2⟩, ?_⟩
  rintro ⟨lo', hi', d'⟩ ⟨h', h1', h2'⟩
  obtain ⟨rfl, rfl, rfl⟩ := Row.unique h h' h1 h2 h1' h2'
  rfl

end SobolMinDistance
