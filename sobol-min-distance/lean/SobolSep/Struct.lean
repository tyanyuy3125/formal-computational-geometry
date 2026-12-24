/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Basic

/-! # Splitting the digits of a close pair

An index below `2^(V+L)` with `V = 2^v` and `L ≤ V` is split into its low `V` digits and its high
`L` digits. For a close pair the low parts are consecutive integers in both coordinates
(`two_level`), on opposite sides when `L ≤ V-2` (`no_same`). The lemma `shape` describes the xor.
These are Lemmas 4.1, 4.2 and 4.3 of the paper. -/
namespace SobolSep
open Finset

/-- high digits -/
def hi (V : ℕ) (u : ℕ → ZMod 2) : ℕ → ZMod 2 := fun j => u (V + j)

/-- Two numbers `a*M+x`, `b*M+y` closer than `c ≤ M` have `|a-b| ≤ 1`. -/
lemma near {M a b x y c : ℕ} (hx : x < M) (hy : y < M) (hc : c ≤ M)
    (h1 : a*M+x < b*M+y+c) (h2 : b*M+y < a*M+x+c) :
    a = b ∨ (b = a+1 ∧ y+M < x+c) ∨ (a = b+1 ∧ x+M < y+c) := by
  rcases lt_trichotomy a b with h | h | h
  · right; left
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e1 : (a+k+1)*M = a*M + M + k*M := by ring
    rw [e1] at h1 h2
    have : k = 0 := by
      by_contra hk
      have : 1 * M ≤ k * M := Nat.mul_le_mul_right _ (by omega)
      omega
    subst this
    exact ⟨rfl, by omega⟩
  · left; exact h
  · right; right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e1 : (b+k+1)*M = b*M + M + k*M := by ring
    rw [e1] at h1 h2
    have : k = 0 := by
      by_contra hk
      have : 1 * M ≤ k * M := Nat.mul_le_mul_right _ (by omega)
      omega
    subst this
    exact ⟨rfl, by omega⟩

lemma val_par {m : ℕ} (hm : 0 < m) (u) : val m u = 2 * val (m-1) u + (u (m-1)).val := by
  have := val_succ (m-1) u; rwa [show m-1+1 = m by omega] at this

/-- The low part of `w` is the low part of `u` plus one in the first coordinate, and the low parts
are consecutive in the second coordinate, in one of the two orders. The high parts then satisfy the
stated inequalities. -/
def Lo (V L c : ℕ) (u w : ℕ → ZMod 2) : Prop :=
  val V w = val V u + 1 ∧ val L (hi V w) + 2^L < val L (hi V u) + c ∧
  ((val V (pas (V+L) w) = val V (pas (V+L) u) + 1 ∧
      val L (pas L (hi V w)) + 2^L < val L (pas L (hi V u)) + c) ∨
   (val V (pas (V+L) u) = val V (pas (V+L) w) + 1 ∧
      val L (pas L (hi V u)) + 2^L < val L (pas L (hi V w)) + c))

/-- The last low row of `P` sees only the last low digit. -/
lemma pas_par {v L : ℕ} {u : ℕ → ZMod 2} (hL : L ≤ 2^v)
    (h0 : L = 2^v → u (2^v+L-1) = 0) : pas (2^v+L) u (2^v-1) = u (2^v-1) := by
  have hV : 0 < 2^v := by positivity
  rw [pas_lo _ (by omega)]
  have h1 := pas_last (2^v-1) u
  rw [show 2^v-1+1 = 2^v by omega] at h1
  rw [h1]
  suffices pas L (fun j => u (2^v+j)) (2^v-1) = 0 by rw [this, add_zero]
  rcases Nat.lt_or_ge L (2^v) with h | h
  · exact pas_big _ (by omega)
  · have hE : L = 2^v := le_antisymm hL h
    have h2 := pas_last (2^v-1) (fun j => u (2^v+j))
    rw [show 2^v-1+1 = L by omega] at h2
    rw [h2, ← h0 hE]; congr 1; omega

/-- Two distinct indices with scaled distances below `c ≤ 2^L` have consecutive low parts. -/
lemma two_level {v L c : ℕ} {u w : ℕ → ZMod 2} (hL : L ≤ 2^v) (hc : c ≤ 2^L)
    (hu : L = 2^v → u (2^v+L-1) = 0) (hw : L = 2^v → w (2^v+L-1) = 0)
    (hx1 : val (2^v+L) u < val (2^v+L) w + c) (hx2 : val (2^v+L) w < val (2^v+L) u + c)
    (hy1 : val (2^v+L) (pas (2^v+L) u) < val (2^v+L) (pas (2^v+L) w) + c)
    (hy2 : val (2^v+L) (pas (2^v+L) w) < val (2^v+L) (pas (2^v+L) u) + c)
    (hne : ¬ ∀ i < 2^v+L, u i = w i) : Lo (2^v) L c u w ∨ Lo (2^v) L c w u := by
  have hV : 0 < 2^v := by positivity
  have hh : ∀ x : ℕ → ZMod 2, val L (fun j => pas (2^v+L) x (2^v+j)) = val L (pas L (hi (2^v) x)) :=
    fun x => val_congr fun i _ => pas_hi i x hL
  rw [val_add, val_add] at hx1 hx2 hy1 hy2
  rw [hh, hh] at hy1 hy2
  have p1 := val_par hV u
  have p2 := val_par hV w
  have p3 := val_par hV (pas (2^v+L) u)
  have p4 := val_par hV (pas (2^v+L) w)
  rw [pas_par hL hu] at p3
  rw [pas_par hL hw] at p4
  have q1 := zv (u (2^v-1)); have q2 := zv (w (2^v-1))
  have X := near (val_lt L _) (val_lt L _) hc hx1 hx2
  have Y := near (val_lt L _) (val_lt L _) hc hy1 hy2
  have l1 := val_lt L (hi (2^v) u)
  unfold Lo
  rcases X with X | X | X
  · rcases Y with Y | Y | Y
    · exfalso; apply hne
      have a1 := val_inj X
      have a2 := val_inj Y
      have a3 : ∀ i < L, pas L (hi (2^v) u) i = pas L (hi (2^v) w) i := by
        intro i hi'
        have := a2 i (by omega)
        rw [pas_lo _ (by omega), pas_lo _ (by omega), pas_congr a1] at this
        exact add_left_cancel this
      intro i hi'
      by_cases h : i < 2^v
      · exact a1 i h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
        have hj : j < L := by omega
        have := pas_pas (hi (2^v) u) hj
        rw [pas_congr a3, pas_pas _ hj] at this
        exact this.symm
    · omega
    · omega
  · left; refine ⟨X.1, X.2, ?_⟩
    rcases Y with Y | Y | Y
    · omega
    · left; exact Y
    · right; exact Y
  · right; refine ⟨X.1, X.2, ?_⟩
    rcases Y with Y | Y | Y
    · omega
    · right; exact Y
    · left; exact Y

/-- last two digits of consecutive integers -/
lemma step2 {m : ℕ} {u w : ℕ → ZMod 2} (h : val (m+2) w = val (m+2) u + 1) :
    w (m+1) = u (m+1) + 1 ∧ w m + u m = u (m+1) := by
  have h1 := val_succ (m+1) w; have h2 := val_succ (m+1) u
  have h3 := val_succ m w; have h4 := val_succ m u
  rw [show m+1+1 = m+2 from rfl] at h1 h2
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v0 : (0 : ZMod 2).val = 0 := rfl
  rcases z2 (w (m+1)) with a | a <;> rcases z2 (u (m+1)) with b | b <;>
    rcases z2 (w m) with c | c <;> rcases z2 (u m) with d | d <;>
    rw [a] at h1 <;> rw [b] at h2 <;> rw [c] at h3 <;> rw [d] at h4 <;>
    simp only [v0, v1] at h1 h2 h3 h4 <;>
    first
    | (exfalso; omega)
    | (rw [a, b, c, d]; decide)

/-- For `L ≤ V-2` the neighbours lie on opposite sides in `x` and `y`. -/
lemma no_same {v L : ℕ} (hv : 1 ≤ v) (hL : L + 2 ≤ 2^v) {u w : ℕ → ZMod 2}
    (hx : val (2^v) w = val (2^v) u + 1)
    (hy : val (2^v) (pas (2^v+L) w) = val (2^v) (pas (2^v+L) u) + 1) : False := by
  obtain ⟨n, hn⟩ : ∃ n, 2^v = n + 2 := ⟨2^v-2, by omega⟩
  have hodd : ((n+1 : ℕ) : ZMod 2) = 1 := by
    have h2 : ((2^v : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
    rw [hn] at h2; push_cast at h2 ⊢
    linear_combination h2 - zaa 1 + zaa 1 - (1:ZMod 2) * zaa 1 + zaa 1 - zaa 1
  have key : ∀ x : ℕ → ZMod 2, pas (2^v+L) x (n+1) = x (n+1) ∧ pas (2^v+L) x n = x n + x (n+1) := by
    intro x
    have a1 := pas_par (v := v) (L := L) (u := x) (by omega) (fun h => by omega)
    rw [show 2^v-1 = n+1 by omega] at a1
    refine ⟨a1, ?_⟩
    rw [pas_lo _ (by omega), pas_big _ (show L ≤ n by omega), add_zero, hn]
    have : pas (n+2) x n = pas (n+1) x n + ((n+1).choose n : ZMod 2) * x (n+1) :=
      sum_range_succ _ _
    rw [this, pas_last, Nat.choose_succ_self_right, hodd, one_mul]
  have kx := key u; have ky := key w
  generalize pas (2^v+L) u = yu at *
  generalize pas (2^v+L) w = yw at *
  rw [hn] at hx hy
  have s1 := step2 hx
  have s2 := step2 hy
  have h1 := s1.2; have h2 := s2.2
  rw [ky.2, kx.2, kx.1] at h2
  rw [s1.1] at h2
  have : (1 : ZMod 2) = 0 := by
    linear_combination h2 - h1 - zaa (u (n+1))
  exact absurd this (by decide)

/-- In the opposite case the xor of the high digits, or its image under `P`, is `1…10…0`. -/
lemma shape {v L : ℕ} (hL : L < 2^v) {u w : ℕ → ZMod 2}
    (hx : val (2^v) w = val (2^v) u + 1)
    (hy : val (2^v) (pas (2^v+L) u) = val (2^v) (pas (2^v+L) w) + 1) :
    (∃ k, ∀ i < L, pas L (fun j => hi (2^v) u j + hi (2^v) w j) i = if i < k then 1 else 0) ∨
    ((∃ k, ∀ i < L, hi (2^v) u i + hi (2^v) w i = if i < k then 1 else 0) ∧
      ∀ i < 2^v, u i + w i = 1 + if i < L then hi (2^v) u i + hi (2^v) w i else 0) := by
  have hV : 0 < 2^v := by positivity
  set δ : ℕ → ZMod 2 := fun j => hi (2^v) u j + hi (2^v) w j with hδ
  have hs : ∀ i < 2^v, pas (2^v+L) u i + pas (2^v+L) w i
      = pas (2^v) (fun j => u j + w j) i + pas L δ i := by
    intro i hi'
    rw [pas_lo _ hi', pas_lo _ hi', pas_add, hδ, pas_add]; exact add_add_add_comm _ _ _ _
  have par := pas_par (v := v) (L := L) (u := u) hL.le (fun h => by omega)
  have par' := pas_par (v := v) (L := L) (u := w) hL.le (fun h => by omega)
  have hx' : val (2^v-1+1) w = val (2^v-1+1) u + 1 := by
    rwa [show 2^v-1+1 = 2^v by omega]
  have hy' : val (2^v-1+1) (pas (2^v+L) u) = val (2^v-1+1) (pas (2^v+L) w) + 1 := by
    rwa [show 2^v-1+1 = 2^v by omega]
  rcases z2 (u (2^v-1)) with h0 | h0
  · left
    have a1 := step_even hx' h0
    obtain ⟨k, -, a2⟩ := step_xor hy
    refine ⟨k, fun i hi' => ?_⟩
    have b1 := hs i (by omega)
    rw [pas_congr (w := e (2^v-1)) (fun j hj => a1 j (by omega)), pas_e (by omega),
      add_comm (pas (2^v+L) u i), a2 i (by omega)] at b1
    split_ifs at b1 ⊢
    · linear_combination -b1 - two
    · linear_combination -b1
  · right
    have hw0 : w (2^v-1) = 0 := by
      have p1 := val_par hV u
      have p2 := val_par hV w
      rcases z2 (w (2^v-1)) with h | h
      · exact h
      · rw [h0] at p1; rw [h] at p2; omega
    have a1 := step_even hy' (by rw [par', hw0])
    obtain ⟨k, -, a2⟩ := step_xor hx
    have b0 : ∀ i < 2^v, pas (2^v) (fun j => u j + w j) i = pas L δ i + e (2^v-1) i := by
      intro i hi'
      have b1 := hs i hi'
      rw [add_comm, a1 i (by omega)] at b1
      linear_combination -b1 - pas L δ i * two
    have b2 : ∀ i < 2^v, u i + w i = 1 + if i < L then δ i else 0 := by
      intro i hi'
      have b3 := pas_pas (fun j => u j + w j) hi'
      rw [pas_congr b0, pas_add, pas_e hi',
        pas_ext hL.le (fun j hj _ => pas_big δ hj)] at b3
      rw [← b3]
      split_ifs with h
      · rw [pas_pas _ h]; ring
      · rw [pas_big _ (by omega)]; ring
    refine ⟨⟨k, fun i hi' => ?_⟩, b2⟩
    have b4 := b2 i (by omega)
    rw [a2 i (by omega), ite_eq_left hi'] at b4
    change δ i = _
    split_ifs at b4 ⊢
    · linear_combination -b4 - two
    · linear_combination -b4

end SobolSep
