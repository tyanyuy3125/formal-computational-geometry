/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.CandB

/-! # Suzuki's conjecture and the exact minimum distance for every `N ≥ 5`

`Block` lists the ranges of `N` on which the minimum distance is constant. Each range starts just
after a candidate pair and ends with the next one. The constructors `i`, `iii`, `iv`, `iv'`, `ii` are
the rows (a), (b), (c), (d), (e) of Table 1 of the paper. -/
namespace SobolSep
open Finset

/-- The candidate pairs of Suzuki's Theorem 4.1 (there `v > w ≥ 1`, so `v ≥ 2`). -/
def Candidate (p q : ℕ) : Prop := ∃ v, 2 ≤ v ∧
  ((p = 1 ∧ q = 2^(2^v-1) + 1) ∨
   (p = 2^(2^(v-1)-1) ∧ q = 2^(2^v-1) - 2^(2^(v-1))) ∨
   (p = 2^(2^v+1) - 8 ∧ q = 2^(2^v+1) + 4) ∨
   ∃ w, 1 ≤ w ∧ w < v ∧ p = 2^(2^v+2^w-1) + 2^(2^v-1) ∧ q = 2^(2^v+2^w) - 2^(2^v))

/-- `(p,q)` updates the minimum distance: it is strictly closer than every pair of indices below `q`. -/
def Updates (p q : ℕ) : Prop :=
  p < q ∧ ∀ p' q', p' < q' → q' < q → dist (sobol p) (sobol q) < dist (sobol p') (sobol q')

/-- The same with pairs ordered by `(q,p)`: closer than every earlier pair. -/
def UpdatesLex (p q : ℕ) : Prop :=
  p < q ∧ ∀ p' q', p' < q' → (q' < q ∨ q' = q ∧ p' < p) →
    dist (sobol p) (sobol q) < dist (sobol p') (sobol q')

/-- `Block lo hi pc d`: the first `N` points have minimum distance `d` for `lo ≤ N ≤ hi`,
and the next update is the pair `(pc, hi)`. A range is named after the case of Suzuki's Theorem 4.1
of the pair that opens it. The case `iv'` is the last range opened by a pair (iv), `w = v - 1`. -/
inductive Block : ℕ → ℕ → ℕ → ℝ → Prop
  | i (v : ℕ) (hv : 2 ≤ v) :
      Block (2^(2^v-1) + 2) (2^(2^v+1) + 4) (2^(2^v+1) - 8) (1 / 2^(2^v))
  | iii (v : ℕ) (hv : 2 ≤ v) :
      Block (2^(2^v+1) + 5) (2^(2^v+2) - 2^(2^v)) (2^(2^v+1) + 2^(2^v-1)) (3 / 2^(2^v+2))
  | iv (v w : ℕ) (hw : 1 ≤ w) (hwv : w + 1 < v) :
      Block (2^(2^v+2^w) - 2^(2^v) + 1) (2^(2^v+2^(w+1)) - 2^(2^v))
        (2^(2^v+2^(w+1)-1) + 2^(2^v-1)) (2 / 2^(2^v+2^w))
  | iv' (w : ℕ) (hw : 1 ≤ w) :
      Block (2^(2^(w+1)+2^w) - 2^(2^(w+1)) + 1) (2^(2^(w+2)-1) - 2^(2^(w+1)))
        (2^(2^(w+1)-1)) (2 / 2^(2^(w+1)+2^w))
  | ii (v : ℕ) (hv : 1 ≤ v) :
      Block (2^(2^(v+1)-1) - 2^(2^v) + 1) (2^(2^(v+1)-1) + 1) 1 (2 / 2^(2^(v+1)))

lemma four_le {v : ℕ} (hv : 2 ≤ v) : 4 ≤ 2^v := by
  calc 4 = 2^2 := rfl
       _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv

lemma dist_i {u : ℕ} (hu : 1 ≤ u) : dist (sobol 1) (sobol (2^(2^u-1)+1)) = 1 / 2^(2^u) := by
  have hV := pow_two_le hu
  have h1 := pow_half (L := 2^u) (by omega)
  have h2 : 2 ≤ 2^(2^u-1) := pow_two_le (by omega)
  rw [dist_of (m := 2^u) (by omega) (by omega) (cand_i hu)]; simp

lemma dist_ii {v : ℕ} (hv : 1 ≤ v) :
    dist (sobol (2^(2^v-1))) (sobol (2^(2^(v+1)-1) - 2^(2^v))) = 2 / 2^(2^(v+1)) := by
  have hV := pow_two_le hv
  have e1 : 2^(v+1) = 2^v+2^v := by ring
  have h := cand_ii v hv
  rw [← e1] at h
  rw [dist_of (m := 2^(v+1)) (Nat.pow_lt_pow_right (by norm_num) (by omega)) ?_ h]
  · simp
  · exact (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

lemma dist_iii {v : ℕ} (hv : 2 ≤ v) :
    dist (sobol (2^(2^v+1) - 8)) (sobol (2^(2^v+1) + 4)) = 3 / 2^(2^v+2) := by
  have hV := four_le hv
  have h1 : 2^(2^v+2) = 2 * 2^(2^v+1) := by ring
  have h2 : 2^4 ≤ 2^(2^v) := Nat.pow_le_pow_right (by norm_num) hV
  have h3 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
  rw [dist_of (m := 2^v+2) (by omega) (by omega) (cand_iii hv)]; simp

lemma dist_iv {v w : ℕ} (hwv : w < v) :
    dist (sobol (2^(2^v+2^w-1) + 2^(2^v-1))) (sobol (2^(2^v+2^w) - 2^(2^v)))
      = 2 / 2^(2^v+2^w) := by
  have hW : 0 < 2^w := by positivity
  have hV : 0 < 2^v := by positivity
  have h1 := pow_half (L := 2^v+2^w) (by omega)
  have h2 : 2^(2^v-1) < 2^(2^v+2^w-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : 0 < 2^(2^v) := by positivity
  have h4 : 0 < 2^(2^v-1) := by positivity
  rw [dist_of (m := 2^v+2^w) (by omega) (by omega) (cand_iv hwv)]; simp

/-- The point with index `lo - 1` belongs to a pair with distance `d`. -/
theorem Block.attained {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) :
    ∃ p q, p < q ∧ q + 1 = lo ∧ dist (sobol p) (sobol q) = d := by
  cases h with
  | i v hv => exact ⟨_, _, by have : 0 < 2^(2^v-1) := by positivity
                              omega, rfl, dist_i (by omega)⟩
  | iii v hv => exact ⟨_, _, by have : 0 < 2^(2^v+1) := by positivity
                                omega, rfl, dist_iii hv⟩
  | iv v w hw hwv =>
    refine ⟨_, _, ?_, rfl, dist_iv (by omega)⟩
    have hV : 0 < 2^v := by positivity
    have h0 := pow_two_le hw
    have h1 := pow_half (L := 2^v+2^w) (by omega)
    have h2 := pow_half (L := 2^v) Nat.one_le_two_pow
    have h3 : 2^(2^v+1) ≤ 2^(2^v+2^w-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 0 < 2^(2^v-1) := by positivity
    rw [pow_succ] at h3
    omega
  | iv' w hw =>
    refine ⟨_, _, ?_, rfl, dist_iv (by omega)⟩
    have h0 := pow_two_le hw
    have h1 := pow_half (L := 2^(w+1)+2^w) (by omega)
    have h2 := pow_half (L := 2^(w+1)) Nat.one_le_two_pow
    have h3 : 2^(2^(w+1)+1) ≤ 2^(2^(w+1)+2^w-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 0 < 2^(2^(w+1)-1) := by positivity
    rw [pow_succ] at h3
    omega
  | ii v hv =>
    refine ⟨_, _, ?_, rfl, dist_ii hv⟩
    have h0 := pow_two_le hv
    have h2 := pow_half (L := 2^v) Nat.one_le_two_pow
    have h3 : 2^(2^v+1) ≤ 2^(2^(v+1)-1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ 2 v]; omega)
    have h4 : 0 < 2^(2^v-1) := by positivity
    rw [pow_succ] at h3
    omega

/-- Up to index `hi`, every pair except `(pc, hi)` has distance at least `d`. This is Proposition 2.1
of the paper. -/
theorem Block.lower {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) {p q : ℕ} (hpq : p < q)
    (hq : q ≤ hi) (hne : ¬ (p = pc ∧ q = hi)) : d ≤ dist (sobol p) (sobol q) := by
  cases h with
  | i v hv =>
    have hV := four_le hv
    have h1 : 2^(2^v+2) = 2 * 2^(2^v+1) := by ring
    have h2 : 2^4 ≤ 2^(2^v) := Nat.pow_le_pow_right (by norm_num) hV
    have h3 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
    have hq' : q < 2^(2^v+2) := by omega
    have := dist_ge (hpq.trans hq') hq' (c := 4) fun hn => by
      obtain ⟨a, b⟩ := pairs_iii hv hpq hq' hn
      have := b (by omega)
      exact hne ⟨by omega, by omega⟩
    refine le_of_eq_of_le ?_ this
    rw [pow_add]; push_cast; field_simp; norm_num
  | iii v hv =>
    have h2 : 0 < 2^(2^v) := by positivity
    have h3 : 2^(2^v) < 2^(2^v+2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hq' : q < 2^(2^v+2) := by omega
    have := dist_ge (hpq.trans hq') hq' (c := 3) fun hn => by
      obtain ⟨a, b⟩ := pairs_iv2 hv hpq hq' hn
      exact hne ⟨b (by omega), by omega⟩
    simpa using this
  | iv v w hw hwv =>
    have hW := pow_two_le hw
    have e1 : 2^(w+1) = 2^w+2^w := by ring
    rw [e1] at hq hne
    have h2 : 0 < 2^(2^v) := by positivity
    have h3 : 2^(2^v) < 2^(2^v+(2^w+2^w)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hq' : q < 2^(2^v+(2^w+2^w)) := by omega
    have := dist_ge (hpq.trans hq') hq' (c := 2*2^(2^w)) fun hn => by
      obtain ⟨a, b⟩ := pairs_iv hw hwv hpq hq' hn
      exact hne ⟨b (by omega), by omega⟩
    refine le_of_eq_of_le ?_ this
    rw [← add_assoc, pow_add _ _ (2^w)]; push_cast; field_simp
    try ring
  | iv' w hw =>
    have hW := pow_two_le hw
    have e1 : 2^(w+2) = 2^(w+1)+(2^w+2^w) := by ring
    have e2 : 2^(w+1) = 2^w+2^w := by ring
    rw [e1] at hq hne
    have h2 : 0 < 2^(2^(w+1)) := by positivity
    have h3 : 2^(2^(w+1)) < 2^(2^(w+1)+(2^w+2^w)-1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h4 := pow_half (L := 2^(w+1)+(2^w+2^w)) (by omega)
    have hq' : q < 2^(2^(w+1)+(2^w+2^w)-1) := by omega
    have hq2 : q < 2^(2^(w+1)+(2^w+2^w)) := by omega
    have := dist_ge (hpq.trans hq2) hq2 (c := 2*2^(2^w)) fun hn => by
      obtain ⟨a, b⟩ := pairs_ii hw hpq hq' hn
      exact hne ⟨b (by omega), by omega⟩
    refine le_of_eq_of_le ?_ this
    rw [← add_assoc, pow_add _ _ (2^w)]; push_cast; field_simp
    try ring
  | ii v hv =>
    have hV := four_le (v := v+1) (by omega)
    have h4 := pow_half (L := 2^(v+1)) (by omega)
    have h5 : 2 ≤ 2^(2^(v+1)-1) := pow_two_le (by omega)
    have hq2 : q < 2^(2^(v+1)) := by omega
    have := dist_ge (hpq.trans hq2) hq2 (c := 2) fun hn =>
      hne (pairs_i (by omega) hpq hq hn)
    simpa using this

/-- Every `N ≥ 5` lies in a block. -/
theorem exists_block {N : ℕ} (hN : 5 ≤ N) : ∃ lo hi pc d, Block lo hi pc d ∧ lo ≤ N ∧ N ≤ hi := by
  by_cases h9 : N ≤ 9
  · exact ⟨_, _, _, _, .ii 1 le_rfl, by norm_num; omega, by norm_num; omega⟩
  have hv : ∃ v, 2 ≤ v ∧ 2^(2^v-1)+1 < N ∧ N ≤ 2^(2^(v+1)-1)+1 := by
    have key : ∀ k, N ≤ 2^(2^(k+2)-1)+1 → ∃ v, 2 ≤ v ∧ 2^(2^v-1)+1 < N ∧ N ≤ 2^(2^(v+1)-1)+1 := by
      intro k
      induction k with
      | zero => intro h; norm_num at h; omega
      | succ k ih =>
        intro h
        by_cases h' : N ≤ 2^(2^(k+2)-1)+1
        · exact ih h'
        · exact ⟨k+2, by omega, by omega, h⟩
    apply key N
    have a1 : N < 2^N := Nat.lt_two_pow_self
    have a2 : N + 2 < 2^(N+2) := Nat.lt_two_pow_self
    have a3 : 2^N ≤ 2^(2^(N+2)-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨v, hv, h1, h2⟩ := hv
  by_cases c1 : N ≤ 2^(2^v+1)+4
  · exact ⟨_, _, _, _, .i v hv, by omega, c1⟩
  by_cases c2 : N ≤ 2^(2^v+2) - 2^(2^v)
  · exact ⟨_, _, _, _, .iii v hv, by omega, c2⟩
  have key : ∀ j w, 1 ≤ w → w + j + 1 = v → 2^(2^v+2^w) - 2^(2^v) < N →
      ∃ lo hi pc d, Block lo hi pc d ∧ lo ≤ N ∧ N ≤ hi := by
    intro j
    induction j with
    | zero =>
      intro w hw hj hlt
      obtain rfl : v = w + 1 := by omega
      by_cases c3 : N ≤ 2^(2^(w+2)-1) - 2^(2^(w+1))
      · exact ⟨_, _, _, _, .iv' w hw, by omega, c3⟩
      · exact ⟨_, _, _, _, .ii (w+1) (by omega), by
          rw [show w+1+1 = w+2 from rfl]; omega, h2⟩
    | succ j ih =>
      intro w hw hj hlt
      by_cases c3 : N ≤ 2^(2^v+2^(w+1)) - 2^(2^v)
      · exact ⟨_, _, _, _, .iv v w hw (by omega), by omega, c3⟩
      · exact ih (w+1) (by omega) (by omega) (by omega)
  exact key (v-2) 1 le_rfl (by omega) (by simpa using c2)

/-- set of distances between distinct points among the first `N` -/
def dists (N : ℕ) : Set ℝ := {r | ∃ p q, p < q ∧ q < N ∧ r = dist (sobol p) (sobol q)}

theorem Block.isLeast {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) {N : ℕ} (h1 : lo ≤ N)
    (h2 : N ≤ hi) : IsLeast (dists N) d := by
  constructor
  · obtain ⟨p, q, a, b, c⟩ := h.attained
    exact ⟨p, q, a, by omega, c.symm⟩
  · rintro _ ⟨p, q, a, b, rfl⟩
    exact h.lower a (by omega) (by omega)

/-- **Exact minimum distance for every `N ≥ 5`** (values listed in `Block`). -/
theorem min_dist_every_N {N : ℕ} (hN : 5 ≤ N) :
    ∃ lo hi pc d, Block lo hi pc d ∧ lo ≤ N ∧ N ≤ hi ∧ IsLeast (dists N) d := by
  obtain ⟨lo, hi, pc, d, h, a, b⟩ := exists_block hN
  exact ⟨lo, hi, pc, d, h, a, b, h.isLeast a b⟩

theorem Block.candidate {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) : Candidate pc hi := by
  cases h with
  | i v hv => exact ⟨v, hv, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  | iii v hv => exact ⟨v, hv, .inr (.inr (.inr ⟨1, le_rfl, by omega, rfl, rfl⟩))⟩
  | iv v w hw hwv => exact ⟨v, by omega, .inr (.inr (.inr ⟨w+1, by omega, hwv, rfl, rfl⟩))⟩
  | iv' w hw => exact ⟨w+2, by omega, .inr (.inl ⟨rfl, rfl⟩)⟩
  | ii v hv => exact ⟨v+1, by omega, .inl ⟨rfl, rfl⟩⟩

lemma dist24 : dist (sobol 2) (sobol 4) = 1/8 := by
  rw [dist_of (m := 3) (c := 1) (by norm_num) (by norm_num) (by decide)]; norm_num

lemma small {p q : ℕ} (hpq : p < q) (hq : q ≤ 4) (hne : ¬ (p = 2 ∧ q = 4)) :
    1/4 ≤ dist (sobol p) (sobol q) := by
  have key : ∀ q < 5, ∀ p < q, ¬ (p = 2 ∧ q = 4) → 2 ≤ D 3 p q := by decide
  have := dist_ge (m := 3) (c := 2) (p := p) (q := q) (by omega) (by omega) (by
    rw [near_iff, not_lt]; exact key q (by omega) p hpq hne)
  norm_num at this ⊢; exact this

lemma dist12 : dist (sobol 1) (sobol 2) = 1/4 := by
  rw [dist_of (m := 3) (c := 2) (by norm_num) (by norm_num) (by decide)]; norm_num

/-- every candidate closes a block, except `(2,4)` -/
theorem Candidate.block {p q : ℕ} (h : Candidate p q) :
    (p = 2 ∧ q = 4) ∨ ∃ lo d, Block lo q p d := by
  obtain ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨w, hw, hwv, rfl, rfl⟩⟩ := h
  · obtain ⟨u, rfl⟩ : ∃ u, v = u+1 := ⟨v-1, by omega⟩
    exact .inr ⟨_, _, .ii u (by omega)⟩
  · by_cases h2 : v = 2
    · subst h2; left; norm_num
    · obtain ⟨u, rfl⟩ : ∃ u, v = u+2 := ⟨v-2, by omega⟩
      exact .inr ⟨_, _, .iv' u (by omega)⟩
  · exact .inr ⟨_, _, .i v hv⟩
  · by_cases h2 : w = 1
    · subst h2; exact .inr ⟨_, _, .iii v hv⟩
    · obtain ⟨u, rfl⟩ : ∃ u, w = u+1 := ⟨w-1, by omega⟩
      exact .inr ⟨_, _, .iv v u (by omega) hwv⟩

theorem Block.pc_lt {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) :
    pc < hi ∧ dist (sobol pc) (sobol hi) < d := by
  have hr : ∀ a b : ℕ, a < b → (2:ℝ)/2^b < 2/2^a := fun a b h =>
    div_lt_div_of_pos_left (by norm_num) (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
  cases h with
  | i v hv =>
    refine ⟨by have : 0 < 2^(2^v+1) := by positivity
               omega, ?_⟩
    rw [dist_iii hv, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) < 2^(2^v) := by positivity
    nlinarith
  | iii v hv =>
    constructor
    · have h2 := pow_half (L := 2^v) Nat.one_le_two_pow
      have h3 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
      have h4 : 2^(2^v+2) = 4 * 2^(2^v) := by ring
      have h5 : 0 < 2^(2^v-1) := by positivity
      omega
    · have := dist_iv (v := v) (w := 1) (by omega)
      rw [pow_one, show 2^v+2-1 = 2^v+1 from rfl] at this
      rw [this]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  | iv v w hw hwv =>
    have h0 := pow_two_le (v := w+1) (by omega)
    have hV : 0 < 2^v := by positivity
    constructor
    · have h1 := pow_half (L := 2^v+2^(w+1)) (by omega)
      have h2 := pow_half (L := 2^v) Nat.one_le_two_pow
      have h3 : 2^(2^v+1) ≤ 2^(2^v+2^(w+1)-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 0 < 2^(2^v-1) := by positivity
      rw [pow_succ] at h3
      omega
    · rw [dist_iv hwv]
      exact hr _ _ (by rw [pow_succ 2 w]; have : 0 < 2^w := by positivity
                       omega)
  | iv' w hw =>
    have h0 := pow_two_le hw
    have e2 : 2^(w+1) = 2^w+2^w := by ring
    have e3 : 2^(w+2) = 2^(w+1)+2^(w+1) := by ring
    constructor
    · have h2 := pow_half (L := 2^(w+1)) Nat.one_le_two_pow
      have h3 : 2^(2^(w+1)+1) ≤ 2^(2^(w+2)-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 0 < 2^(2^(w+1)-1) := by positivity
      rw [pow_succ] at h3
      omega
    · have := dist_ii (v := w+1) (by omega)
      rw [show w+1+1 = w+2 from rfl] at this
      rw [this]
      exact hr _ _ (by omega)
  | ii v hv =>
    refine ⟨by have : 0 < 2^(2^(v+1)-1) := by positivity
               omega, ?_⟩
    rw [dist_i (by omega)]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- A candidate is strictly closer than every other pair up to its larger index. -/
theorem Candidate.strict {p q : ℕ} (h : Candidate p q) : p < q ∧
    ∀ p' q', p' < q' → q' ≤ q → ¬ (p' = p ∧ q' = q) →
      dist (sobol p) (sobol q) < dist (sobol p') (sobol q') := by
  rcases h.block with ⟨rfl, rfl⟩ | ⟨lo, d, b⟩
  · refine ⟨by norm_num, fun p' q' a c e => lt_of_lt_of_le ?_ (small a c e)⟩
    rw [dist24]; norm_num
  · exact ⟨b.pc_lt.1, fun p' q' a c e => b.pc_lt.2.trans_le (b.lower a c e)⟩

/-- **Suzuki's conjecture** (arXiv 2508.14803, end of Section 4): for `q ≥ 4`, the pair `(x_p, x_q)`
updates the minimum distance if and only if it is one of the candidates of his Theorem 4.1. -/
theorem suzuki_conjecture {p q : ℕ} (hq : 4 ≤ q) : Updates p q ↔ Candidate p q := by
  constructor
  · rintro ⟨hpq, hu⟩
    rcases Nat.lt_or_ge 4 q with h4 | h4
    · obtain ⟨lo, hi, pc, d, b, h1, h2⟩ := exists_block (N := q) h4
      obtain ⟨p', q', a1, a2, a3⟩ := b.attained
      have h3 := hu p' q' a1 (by omega)
      rw [a3] at h3
      by_cases h5 : p = pc ∧ q = hi
      · rw [h5.1, h5.2]; exact b.candidate
      · exact absurd (b.lower hpq h2 h5) (not_le.mpr h3)
    · obtain rfl : q = 4 := by omega
      by_cases h5 : p = 2
      · subst h5; exact ⟨2, le_rfl, .inr (.inl (by norm_num))⟩
      · have := hu 1 2 (by norm_num) (by norm_num)
        rw [dist12] at this
        exact absurd (small hpq le_rfl (by omega)) (not_le.mpr this)
  · intro h
    exact ⟨h.strict.1, fun p' q' a b => h.strict.2 p' q' a b.le (by omega)⟩

/-- The same for the finer order of pairs, first by `q`, then by `p`. -/
theorem suzuki_conjecture_lex {p q : ℕ} (hq : 4 ≤ q) : UpdatesLex p q ↔ Candidate p q := by
  constructor
  · rintro ⟨h, hu⟩
    exact (suzuki_conjecture hq).mp ⟨h, fun p' q' a b => hu p' q' a (.inl b)⟩
  · intro h
    exact ⟨h.strict.1, fun p' q' a b => h.strict.2 p' q' a (by omega) (by omega)⟩

end SobolSep
