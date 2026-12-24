/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Core
import SobolSep.Struct

/-! # Close pairs of indices

For each range of the table: if `p < q` is closer than the value on that range, then `q` is at least
the end of the range, and there only one `p` is possible. The theorems are `pairs_iii`,
`pairs_iv2`, `pairs_iv`, `pairs_ii`, `pairs_i`, named after the case of Suzuki's Theorem 4.1 that
closes the range. Together they are Proposition 2.1 of the paper: rows (a), (b), (c), (d), (e) are
`pairs_iii`, `pairs_iv2`, `pairs_iv`, `pairs_ii`, `pairs_i`. -/
namespace SobolSep
open Finset

/-- binary digits of `n`, least significant first -/
def dig (n : ℕ) : ℕ → ZMod 2 := fun i => if n.testBit i then 1 else 0

lemma dig_eq_iff {a b i : ℕ} : dig a i = dig b i ↔ a.testBit i = b.testBit i := by
  unfold dig; cases a.testBit i <;> cases b.testBit i <;> simp

lemma dig_one_iff {a i : ℕ} : dig a i = 1 ↔ a.testBit i = true := by
  unfold dig; cases a.testBit i <;> simp

lemma dig_big {n m i : ℕ} (h : n < 2^m) (hi : m ≤ i) : dig n i = 0 := by
  have : n < 2^i := h.trans_le (Nat.pow_le_pow_right (by norm_num) hi)
  simp [dig, Nat.testBit_lt_two_pow this]

lemma dig_inj {a b m : ℕ} (ha : a < 2^m) (hb : b < 2^m) (h : ∀ i < m, dig a i = dig b i) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← dig_eq_iff]
  by_cases hi : i < m
  · exact h i hi
  · rw [dig_big ha (by omega), dig_big hb (by omega)]

lemma hi_dig (V n : ℕ) : hi V (dig n) = dig (n / 2^V) := by
  funext j; simp [hi, dig, Nat.testBit_div_two_pow, add_comm]

lemma dig_mod {V n i : ℕ} (h : i < V) : dig (n % 2^V) i = dig n i := by
  simp [dig, Nat.testBit_mod_two_pow, h]

lemma dig_ones {L i : ℕ} (h : i < L) : dig (2^L-1) i = 1 := by
  simp [dig, Nat.testBit_two_pow_sub_one, h]

lemma dig_pow (k i : ℕ) : dig (2^k) i = e k i := by
  simp [dig, e, Nat.testBit_two_pow, eq_comm]

/-- the four strict inequalities `|X_p - X_q| < c`, `|Y_p - Y_q| < c` at scale `2^m` -/
def Near (m c p q : ℕ) : Prop :=
  val m (dig p) < val m (dig q) + c ∧ val m (dig q) < val m (dig p) + c ∧
  val m (pas m (dig p)) < val m (pas m (dig q)) + c ∧
  val m (pas m (dig q)) < val m (pas m (dig p)) + c

lemma near_Lo {v L c p q : ℕ} (hL : L ≤ 2^v) (hc : c ≤ 2^L)
    (hp : p < 2^(2^v+L)) (hq : q < 2^(2^v+L))
    (hp' : L = 2^v → p < 2^(2^v+L-1)) (hq' : L = 2^v → q < 2^(2^v+L-1))
    (hne : p ≠ q) (h : Near (2^v+L) c p q) :
    Lo (2^v) L c (dig p) (dig q) ∨ Lo (2^v) L c (dig q) (dig p) :=
  two_level hL hc (fun h => dig_big (hp' h) le_rfl) (fun h => dig_big (hq' h) le_rfl)
    h.1 h.2.1 h.2.2.1 h.2.2.2 (fun h => hne (dig_inj hp hq h))

/-- if the smaller low part is zero, the other index has only its digit `V-1` set -/
lemma low_one {V a b : ℕ} (hV : 0 < V) (ha : a % 2^V = 0)
    (h : val V (dig b) = val V (dig a) + 1) : b % 2^V = 2^(V-1) := by
  have h0 : val V (dig a) = 0 := by
    rw [val_congr (w := fun _ => 0), val_zero]
    intro i hi
    rw [← dig_mod hi, ha]; simp [dig]
  have h1 := val_e (V-1)
  rw [show V-1+1 = V by omega] at h1
  have h2 := val_inj (show val V (dig b) = val V (e (V-1)) by omega)
  apply dig_inj (m := V) (Nat.mod_lt _ (by positivity))
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  intro i hi
  rw [dig_mod hi, h2 i hi, dig_pow]

lemma div_lt {V L n : ℕ} (h : n < 2^(V+L)) : n / 2^V < 2^L := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact h

/-- The two exceptional patterns of `core_opp` are not of the form `1…10…0`. Together with
`pas_alt` this excludes them in row (c), Section 6 of the paper. -/
lemma no_shape {W : ℕ} (hW : 2 ≤ W) {f : ℕ → ZMod 2} {k : ℕ}
    (h : (∀ i < W+W, f i = 1 + e (W+W-1) i + kel W 1 0 i) ∨
         (∀ i < W+W, f i = 1 + e (W+W-1) i + kel W 0 1 i))
    (hk : ∀ i < W+W, f i = if i < k then 1 else 0) : False := by
  have e1 : e (W+W-1) (W-1) = 0 := by simp [e]; omega
  have e2 : e (W+W-1) W = 0 := by simp [e]; omega
  have e3 : e (W+W-1) (W+W-1) = 1 := by simp [e]
  have e4 : e (W-1) (W-1) = 1 := by simp [e]
  have e5 : e (W-1) 0 = 0 := by simp [e]; omega
  have tw : (1:ZMod 2) + 1 = 0 := rfl
  rcases h with h | h
  · have a1 := h (W-1) (by omega); have a2 := h W (by omega)
    rw [hk _ (by omega), e1] at a1
    rw [hk _ (by omega), e2] at a2
    simp only [kel, show W-1 < W by omega, ite_true, e4, lt_irrefl, ite_false, Nat.sub_self, e5,
      add_zero, mul_one, mul_zero, tw] at a1 a2
    split_ifs at a1 a2 <;> first | omega | exact absurd a1 (by decide) | exact absurd a2 (by decide)
  · have a1 := h W (by omega); have a2 := h (W+W-1) (by omega)
    rw [hk _ (by omega), e2] at a1
    rw [hk _ (by omega), e3] at a2
    simp only [kel, show ¬ (W+W-1 < W) by omega, lt_irrefl, ite_false,
      add_zero, zero_mul, tw] at a1 a2
    split_ifs at a1 a2 <;> first | omega | exact absurd a1 (by decide) | exact absurd a2 (by decide)

lemma pow_two_le {v : ℕ} (hv : 1 ≤ v) : 2 ≤ 2^v := by
  calc 2 = 2^1 := rfl
       _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv

/-- The high parts of a close pair when `4W ≤ V`: all ones, and only the last digit one. -/
lemma B0 {v w a b : ℕ} (hw : 1 ≤ w) (hwv : w + 1 < v)
    (ha : a < 2^(2^v+(2^w+2^w))) (hb : b < 2^(2^v+(2^w+2^w)))
    (h : Lo (2^v) (2^w+2^w) (2*2^(2^w)) (dig a) (dig b)) :
    a / 2^(2^v) = 2^(2^w+2^w) - 1 ∧ b / 2^(2^v) = 2^(2^w+2^w-1) := by
  have hW := pow_two_le hw
  have hV : 2 * (2^w+2^w) ≤ 2^v := by
    calc 2 * (2^w+2^w) = 2^(w+2) := by ring
         _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact (no_same (by omega) (by omega) h1 h3).elim
  · have sh := shape (by omega) h1 h3
    have da := div_lt ha
    have db := div_lt hb
    rcases core_opp hw h2 h4 with c | c | c
    · rw [hi_dig, hi_dig] at c
      have : 0 < 2^(2^w+2^w) := by positivity
      constructor
      · exact dig_inj da (by omega) fun i hi => by rw [(c i hi).1, dig_ones hi]
      · exact dig_inj db (Nat.pow_lt_pow_right (by norm_num) (by omega))
          fun i hi => by rw [(c i hi).2, dig_pow]
    · exfalso
      rcases sh with ⟨k, hk⟩ | ⟨⟨k, hk⟩, -⟩
      · exact no_shape hW (Or.inr (pas_alt c)) hk
      · exact no_shape hW (Or.inl c) hk
    · exfalso
      rcases sh with ⟨k, hk⟩ | ⟨⟨k, hk⟩, -⟩
      · exact no_shape hW (Or.inl (pas_alt c)) hk
      · exact no_shape hW (Or.inr c) hk

lemma pow_half {L : ℕ} (h : 1 ≤ L) : 2^L = 2 * 2^(L-1) := by
  conv_lhs => rw [show L = L-1+1 by omega, pow_succ]
  ring

lemma top_block {V L q : ℕ} (h : q / 2^V = 2^L - 1) :
    q + 2^V = 2^(V+L) + q % 2^V := by
  have h1 := Nat.div_add_mod q (2^V)
  have h2 : 0 < 2^L := by positivity
  have h3 : 2^V * (q / 2^V) + 2^V = 2^(V+L) := by
    rw [h, pow_add]
    calc 2^V * (2^L-1) + 2^V = 2^V * (2^L - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel h2]
  omega

/-- Closer than case (iv) with `W = 2^w` forces the digits `V, …, V+2W-1` of `q` to be 1. -/
theorem pairs_iv {v w p q : ℕ} (hw : 1 ≤ w) (hwv : w + 1 < v) (hpq : p < q)
    (hq : q < 2^(2^v+(2^w+2^w))) (h : Near (2^v+(2^w+2^w)) (2*2^(2^w)) p q) :
    2^(2^v+(2^w+2^w)) ≤ q + 2^(2^v) ∧
    (q + 2^(2^v) = 2^(2^v+(2^w+2^w)) → p = 2^(2^v+(2^w+2^w)-1) + 2^(2^v-1)) := by
  have hW := pow_two_le hw
  have hV : 2 * (2^w+2^w) ≤ 2^v := by
    calc 2 * (2^w+2^w) = 2^(w+2) := by ring
         _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 2*2^(2^w) ≤ 2^(2^w+2^w) := by
    calc 2*2^(2^w) = 2^(2^w+1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := pow_half (L := 2^w+2^w) (by omega)
  have h3 : 2 ≤ 2^(2^w+2^w-1) := pow_two_le (by omega)
  rcases near_Lo (by omega) hc (hpq.trans hq) hq (fun h => by omega) (fun h => by omega)
    hpq.ne h with g | g
  · obtain ⟨h4, h5⟩ := B0 hw hwv (hpq.trans hq) hq g
    have := Nat.div_le_div_right (c := 2^(2^v)) hpq.le
    omega
  · obtain ⟨h4, h5⟩ := B0 hw hwv hq (hpq.trans hq) g
    have h6 := top_block h4
    refine ⟨by omega, fun h7 => ?_⟩
    have h8 := low_one (by omega) (show q % 2^(2^v) = 0 by omega) g.1
    have h9 := Nat.div_add_mod p (2^(2^v))
    rw [h5, h8, ← pow_add, ← Nat.add_sub_assoc (by omega)] at h9
    exact h9.symm

/-- Closer than case (iv) with `W = V/2`, below `2^(2V-1)`. -/
theorem pairs_ii {w p q : ℕ} (hw : 1 ≤ w) (hpq : p < q)
    (hq : q < 2^(2^(w+1)+(2^w+2^w)-1)) (h : Near (2^(w+1)+(2^w+2^w)) (2*2^(2^w)) p q) :
    2^(2^(w+1)+(2^w+2^w)-1) ≤ q + 2^(2^(w+1)) ∧
    (q + 2^(2^(w+1)) = 2^(2^(w+1)+(2^w+2^w)-1) → p = 2^(2^(w+1)-1)) := by
  have hW := pow_two_le hw
  have hV : 2^w+2^w = 2^(w+1) := by ring
  have hc : 2*2^(2^w) ≤ 2^(2^w+2^w) := by
    calc 2*2^(2^w) = 2^(2^w+1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := pow_half (L := 2^(w+1)+(2^w+2^w)) (by omega)
  have main : ∀ a b : ℕ, a < 2^(2^(w+1)+(2^w+2^w)-1) → b < 2^(2^(w+1)+(2^w+2^w)-1) →
      Lo (2^(w+1)) (2^w+2^w) (2*2^(2^w)) (dig a) (dig b) →
      a / 2^(2^(w+1)) = 2^(2^w+2^w-1) - 1 ∧ b / 2^(2^(w+1)) = 0 := by
    intro a b ha hb' g
    have la : hi (2^(w+1)) (dig a) (2^w+2^w-1) = 0 := dig_big ha (by omega)
    have lb : hi (2^(w+1)) (dig b) (2^w+2^w-1) = 0 := dig_big hb' (by omega)
    have da : a / 2^(2^(w+1)) < 2^(2^w+2^w-1) := div_lt (by
      rwa [← Nat.add_sub_assoc (by omega)])
    have db : b / 2^(2^(w+1)) < 2^(2^w+2^w-1) := div_lt (by
      rwa [← Nat.add_sub_assoc (by omega)])
    obtain ⟨g1, g2, g3⟩ := g
    have hpos : 0 < 2^(2^w+2^w-1) := by positivity
    rcases g3 with ⟨-, g3⟩ | ⟨-, g3⟩
    · have c := core_same hw la lb g2 g3
      rw [hi_dig, hi_dig] at c
      constructor
      · apply dig_inj da (by omega)
        intro i hi
        rw [(c i (by omega)).1, dig_ones hi]
        simp [e]; omega
      · apply dig_inj db (by omega)
        intro i hi
        rw [(c i (by omega)).2]; simp [dig]
    · exfalso
      have kl := @kel_last (2^w) (by omega)
      have e3 : e (2^w+2^w-1) (2^w+2^w-1) = 1 := by simp [e]
      rcases core_opp hw g2 g3 with c | c | c
      · have := (c (2^w+2^w-1) (by omega)).1
        rw [la] at this; exact absurd this (by decide)
      · have := c (2^w+2^w-1) (by omega)
        rw [la, lb, kl, e3] at this; exact absurd this (by decide)
      · have := c (2^w+2^w-1) (by omega)
        rw [la, lb, kl, e3] at this; exact absurd this (by decide)
  have hp := hpq.trans hq
  have h3 : 2 ≤ 2^(2^w+2^w-1) := pow_two_le (by omega)
  have hVL : 2^(w+1)+(2^w+2^w)-1 = 2^(w+1)+(2^w+2^w-1) := Nat.add_sub_assoc (by omega) _
  rcases near_Lo hV.le hc (by omega) (by omega) (fun _ => hp) (fun _ => hq) hpq.ne h with g | g
  · obtain ⟨h4, h5⟩ := main p q hp hq g
    have := Nat.div_le_div_right (c := 2^(2^(w+1))) hpq.le
    omega
  · obtain ⟨h4, h5⟩ := main q p hq hp g
    have h6 := top_block h4
    rw [← hVL] at h6
    refine ⟨by omega, fun h7 => ?_⟩
    have h8 := low_one (by omega) (show q % 2^(2^(w+1)) = 0 by omega) g.1
    have h9 := Nat.div_add_mod p (2^(2^(w+1)))
    rw [h5, h8] at h9
    omega

lemma val_two (u) : val 2 u = 2 * (u 0).val + (u 1).val := by
  simp [val]
lemma pas_two0 (u) : pas 2 u 0 = u 0 + u 1 := by simp [pas, sum_range_succ]
lemma pas_two1 (u) : pas 2 u 1 = u 1 := by simp [pas, sum_range_succ]

lemma div_two_bits {a V : ℕ} (h : a / 2^V < 4) {x y : ZMod 2}
    (h0 : hi V (dig a) 0 = x) (h1 : hi V (dig a) 1 = y) :
    a / 2^V = x.val + 2 * y.val := by
  rw [hi_dig] at h0 h1
  generalize a / 2^V = n at *
  subst h0; subst h1
  interval_cases n <;> decide

/-- Which high parts are possible when `L = 2`. -/
lemma A0 {v c a b : ℕ} (hv : 2 ≤ v) (hc : c ≤ 4)
    (ha : a < 2^(2^v+2)) (hb : b < 2^(2^v+2)) (g : Lo (2^v) 2 c (dig a) (dig b)) :
    (3 < c ∧ a / 2^(2^v) = 1 ∧ b / 2^(2^v) = 2 ∧
      ∀ i < 2^v, dig a i + dig b i = if i < 2 then 0 else 1) ∨
    (3 < c ∧ a / 2^(2^v) = 3 ∧ b / 2^(2^v) = 1) ∨
    (a / 2^(2^v) = 3 ∧ b / 2^(2^v) = 2) := by
  have hV : 4 ≤ 2^v := by calc 4 = 2^2 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have da : a / 2^(2^v) < 4 := div_lt ha
  have db : b / 2^(2^v) < 4 := div_lt hb
  obtain ⟨g1, g2, g3⟩ := g
  rcases g3 with ⟨g3, -⟩ | ⟨g3, g4⟩
  · exact (no_same (by omega) (by omega) g1 g3).elim
  · have sh := shape (by omega) g1 g3
    have qa := fun x y => @div_two_bits a (2^v) da x y
    have qb := fun x y => @div_two_bits b (2^v) db x y
    rw [val_two, val_two] at g2 g4
    rw [pas_two0, pas_two0, pas_two1, pas_two1] at g4
    have qa := qa _ _ rfl rfl
    have qb := qb _ _ rfl rfl
    have s1 : ∀ k, (∀ i < 2, pas 2 (fun j => hi (2^v) (dig a) j + hi (2^v) (dig b) j) i
        = if i < k then 1 else 0) →
        (hi (2^v) (dig a) 0 + hi (2^v) (dig b) 0 + (hi (2^v) (dig a) 1 + hi (2^v) (dig b) 1) = 1 ∨
        hi (2^v) (dig a) 1 + hi (2^v) (dig b) 1 = 0) := by
      intro k hk
      have k0 := hk 0 (by omega); have k1 := hk 1 (by omega)
      rw [pas_two0] at k0; rw [pas_two1] at k1
      rcases Nat.lt_or_ge 0 k with hk' | hk'
      · left; rw [ite_eq_left hk'] at k0; exact k0
      · right; rw [ite_eq_right (by omega)] at k1; exact k1
    have sh' : (hi (2^v) (dig a) 0 + hi (2^v) (dig b) 0
          + (hi (2^v) (dig a) 1 + hi (2^v) (dig b) 1) = 1 ∨
        hi (2^v) (dig a) 1 + hi (2^v) (dig b) 1 = 0) ∨
        (∀ i < 2^v, dig a i + dig b i
          = 1 + if i < 2 then hi (2^v) (dig a) i + hi (2^v) (dig b) i else 0) := by
      rcases sh with ⟨k, hk⟩ | ⟨-, hk⟩
      · left; exact s1 k hk
      · right; exact hk
    have two' : ∀ i, i < 2 → i = 0 ∨ i = 1 := by omega
    generalize ha0 : hi (2^v) (dig a) 0 = a0 at *
    generalize ha1 : hi (2^v) (dig a) 1 = a1 at *
    generalize hb0 : hi (2^v) (dig b) 0 = b0 at *
    generalize hb1 : hi (2^v) (dig b) 1 = b1 at *
    clear sh s1
    have v1 : (1 : ZMod 2).val = 1 := rfl
    have v0 : (0 : ZMod 2).val = 0 := rfl
    have tw : (1:ZMod 2) + 1 = 0 := rfl
    rcases z2 a0 with rfl | rfl <;> rcases z2 a1 with rfl | rfl <;>
      rcases z2 b0 with rfl | rfl <;> rcases z2 b1 with rfl | rfl <;>
      simp only [zero_add, add_zero, v0, v1, tw, mul_zero, mul_one] at g2 g4 qa qb <;>
      first
      | (exfalso; omega)
      | (right; right; exact ⟨qa, qb⟩)
      | (right; left; exact ⟨by omega, qa, qb⟩)
      | (left
         refine ⟨by omega, qa, qb, ?_⟩
         rcases sh' with (s | s) | s
         · exact absurd s (by decide)
         · exact absurd s (by decide)
         · intro i hi'
           rw [s i hi']
           by_cases h2 : i < 2
           · rcases two' i h2 with rfl | rfl <;> simp only [ha0, ha1, hb0, hb1] <;> decide
           · simp [h2])

/-- Nothing closer than case (i) before case (iii). -/
theorem pairs_iii {v p q : ℕ} (hv : 2 ≤ v) (hpq : p < q)
    (hq : q < 2^(2^v+2)) (h : Near (2^v+2) 4 p q) :
    2^(2^v+1) + 4 ≤ q ∧ (q = 2^(2^v+1) + 4 → p + 8 = 2^(2^v+1)) := by
  have hV : 4 ≤ 2^v := by calc 4 = 2^2 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hVV : 16 ≤ 2^(2^v) := by calc 16 = 2^4 := rfl
                                _ ≤ 2^(2^v) := Nat.pow_le_pow_right (by norm_num) hV
  have hp := hpq.trans hq
  have e1 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
  have hle := Nat.div_le_div_right (c := 2^(2^v)) hpq.le
  have mp := Nat.div_add_mod p (2^(2^v))
  have mq := Nat.div_add_mod q (2^(2^v))
  rcases near_Lo (L := 2) (by omega) le_rfl hp hq (fun h => by omega) (fun h => by omega)
    hpq.ne h with g | g
  · rcases A0 hv le_rfl hp hq g with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, hk, k1, k2, k3, k4⟩ := step g.1
      have hk2 : k = 2 := by
        have t := h3 k hk
        rw [k2, k3] at t
        have k5 : ¬ k < 2 := fun h => by rw [ite_eq_left h] at t; exact absurd t (by decide)
        by_contra hne
        have t := h3 2 (by omega)
        rw [k1 2 (by omega), zaa] at t; simp at t
      subst hk2
      have t2 : (q % 2^(2^v)).testBit 2 := by
        rw [← dig_one_iff, dig_mod (by omega), k3]
      have t3 := Nat.ge_two_pow_of_testBit t2
      rw [h2] at mq
      refine ⟨by omega, fun h5 => ?_⟩
      have t4 : q % 2^(2^v) = 2^2 := by omega
      have t5 : p % 2^(2^v) = 2^(2^v) - (7+1) := by
        apply dig_inj (m := 2^v) (Nat.mod_lt _ (by positivity)) (by omega)
        intro i hi
        rw [dig_mod hi]
        have t6 : dig (2^(2^v)-(7+1)) i = if i < 3 then 0 else 1 := by
          unfold dig
          rw [Nat.testBit_two_pow_sub_succ (show 7 < 2^(2^v) by omega),
            show 7 = 2^3-1 from rfl, Nat.testBit_two_pow_sub_one]
          by_cases h : i < 3 <;> simp [h, hi]
        rw [t6]
        rcases lt_trichotomy i 2 with h | h | h
        · have : dig q i = 0 := by rw [← dig_mod hi, t4, dig_pow]; simp [e]; omega
          rw [← k1 i h, this]; simp; omega
        · subst h; simp [k2]
        · rw [(k4 i h hi).1]; simp; omega
      rw [h1] at mp
      omega
    · omega
    · omega
  · rcases A0 hv le_rfl hq hp g with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · rw [h1] at mq; exact ⟨by omega, fun h => by omega⟩
    · rw [h1] at mq; exact ⟨by omega, fun h => by omega⟩

/-- Nothing closer than case (iii) before case (iv) with `W = 2`. -/
theorem pairs_iv2 {v p q : ℕ} (hv : 2 ≤ v) (hpq : p < q)
    (hq : q < 2^(2^v+2)) (h : Near (2^v+2) 3 p q) :
    2^(2^v+2) ≤ q + 2^(2^v) ∧
    (q + 2^(2^v) = 2^(2^v+2) → p = 2^(2^v+1) + 2^(2^v-1)) := by
  have hV : 4 ≤ 2^v := by calc 4 = 2^2 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hp := hpq.trans hq
  have e1 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
  have e2 : 2^(2^v+2) = 4 * 2^(2^v) := by ring
  have hle := Nat.div_le_div_right (c := 2^(2^v)) hpq.le
  have mp := Nat.div_add_mod p (2^(2^v))
  have mq := Nat.div_add_mod q (2^(2^v))
  rcases near_Lo (L := 2) (by omega) (by omega) hp hq (fun h => by omega) (fun h => by omega)
    hpq.ne h with g | g
  · rcases A0 hv (by omega) hp hq g with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h1, h2⟩ <;> omega
  · rcases A0 hv (by omega) hq hp g with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · rw [h1] at mq
      refine ⟨by omega, fun h7 => ?_⟩
      have h8 := low_one (by omega) (show q % 2^(2^v) = 0 by omega) g.1
      rw [h2, h8] at mp
      omega

lemma val_e0 (m : ℕ) : val (m+1) (e 0) = 2^m := by
  induction m with
  | zero => exact val_e 0
  | succ m ih =>
    rw [val_succ, ih, pow_succ]
    simp [e]; ring

lemma pas_e0 (m i : ℕ) : pas (m+1) (e 0) i = e 0 i := by
  unfold pas
  rw [sum_eq_single 0]
  · cases i <;> simp [e]
  · intro j _ hj; simp [e, hj]
  · simp

/-- Nothing closer than case (ii) before case (i). -/
theorem pairs_i {u p q : ℕ} (hu : 2 ≤ u) (hpq : p < q) (hq : q ≤ 2^(2^u-1) + 1)
    (h : Near (2^u) 2 p q) : p = 1 ∧ q = 2^(2^u-1) + 1 := by
  have hV : 4 ≤ 2^u := by calc 4 = 2^2 := rfl
                          _ ≤ 2^u := Nat.pow_le_pow_right (by norm_num) hu
  have hone := fun i => @pas_one u i
  have he := fun i => @pas_e u i
  obtain ⟨n, hn⟩ : ∃ n, 2^u = n + 3 + 1 := ⟨2^u-4, by omega⟩
  rw [hn] at h hq hone he ⊢
  clear hn hV
  simp only [Nat.add_sub_cancel] at hq hone he ⊢
  have e1 : 2^(n+3+1) = 2 * 2^(n+3) := by ring
  have e2 : 2^(n+3) = 8 * 2^n := by ring
  have e3 : 0 < 2^n := by positivity
  have hp4 : p < 2^(n+3+1) := by omega
  have hq4 : q < 2^(n+3+1) := by omega
  obtain ⟨x1, x2, y1, y2⟩ := h
  have xp := val_succ (n+3) (dig p)
  have xq := val_succ (n+3) (dig q)
  have yp := val_succ (n+3) (pas (n+3+1) (dig p))
  rw [pas_last] at yp
  have same : dig p (n+3) ≠ dig q (n+3) := by
    intro h; rw [h] at xp
    exact hpq.ne (dig_inj hp4 hq4 (val_inj (by omega)))
  have hback : ∀ f : ℕ → ZMod 2,
      val (n+3+1) (pas (n+3+1) (dig p)) = val (n+3+1) f → ∀ i < n+3+1, dig p i = pas (n+3+1) f i := by
    intro f hf i hi
    rw [← pas_pas (dig p) hi]; exact pas_congr (val_inj hf) i
  have v1 := val_one (n+3+1)
  have v0 := val_e0 (n+3)
  have pl : p < 2^(n+3) → dig p (n+3) = 0 := fun h => dig_big h le_rfl
  have z0 : (0 : ZMod 2).val = 0 := rfl
  have z1 : (1 : ZMod 2).val = 1 := rfl
  have e00 : e 0 (n+3) = 0 := by simp [e]
  have dq2 : dig (2^(n+3)) (n+3) = 1 := by rw [dig_pow]; simp [e]
  have dq : ∀ i < n+3+1, dig (2^(n+3)+1) i = e 0 i + e (n+3) i := by
    intro i hi
    have : (2^(n+3)+1).testBit i = (decide (i = 0) || decide (i = n+3)) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [Nat.testBit_two_pow_add_gt h]
        have : (1:ℕ).testBit i = decide (i = 0) := by
          rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
        rw [this]; simp [h.ne]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; simp
    unfold dig; rw [this]
    by_cases h0 : i = 0
    · subst h0; simp [e]
    · by_cases h1 : i = n+3 <;> simp [e, h0, h1]
  rcases Nat.lt_or_ge q (2^(n+3)) with c | c
  · exact absurd (by rw [pl (by omega), dig_big c le_rfl]) same
  rcases Nat.lt_or_ge (2^(n+3)) q with c' | c'
  · have hqe : q = 2^(n+3)+1 := by omega
    subst hqe
    have hp3 : p < 2^(n+3) := by
      by_contra hcon
      have : p = 2^(n+3) := by omega
      apply same
      rw [this, dq2, dq _ (by omega), e00]; simp [e]
    rw [pl hp3, z0] at xp yp
    have f1 := val_flip (n+3) (e 0)
    rw [e00, z0, ← val_congr dq] at f1
    have pq : ∀ i < n+3+1, pas (n+3+1) (dig (2^(n+3)+1)) i = 1 + e 0 i := by
      intro i hi
      rw [pas_congr dq, pas_add, pas_e0, he i hi, add_comm]
    have f2 := val_compl (n+3+1) (e 0)
    rw [val_congr pq] at y1 y2
    have f3 := val_flip (n+3) (fun i => 1 + e 0 i)
    simp only [e00, add_zero, z1] at f3
    have : val (n+3+1) (pas (n+3+1) (dig p)) = val (n+3+1) (e 0) ∨
        val (n+3+1) (pas (n+3+1) (dig p)) = val (n+3+1) (fun i => 1 + e 0 i + e (n+3) i) := by
      omega
    rcases this with t | t
    · refine ⟨?_, rfl⟩
      apply dig_inj hp4 (by omega)
      intro i hi
      rw [hback _ t i hi, pas_e0, show (1:ℕ) = 2^0 from rfl, dig_pow]
    · exfalso
      have g := hback _ t
      have g2 : ∀ i < n+3+1, dig p i = 1 + e 0 i + e (n+3) i := by
        intro i hi
        rw [g i hi, pas_add, pas_add (n+3+1) (fun _ => 1), pas_e0, he i hi, hone i hi]; ring
      rw [val_congr g2] at x1 x2
      omega
  · exfalso
    have hqe : q = 2^(n+3) := by omega
    subst hqe
    rw [pl hpq, z0] at xp yp
    have f1 := val_e (n+3)
    have dq : ∀ i < n+3+1, dig (2^(n+3)) i = e (n+3) i := fun i _ => dig_pow _ _
    have pq : ∀ i < n+3+1, pas (n+3+1) (dig (2^(n+3))) i = 1 := by
      intro i hi; rw [pas_congr dq, he i hi]
    rw [val_congr dq] at x1 x2
    rw [val_congr pq] at y1 y2
    have f3 := val_flip (n+3) (fun _ => 1)
    simp only [z1] at f3
    have l := val_lt (n+3+1) (pas (n+3+1) (dig p))
    have g := hback (fun i => 1 + e (n+3) i) (by omega)
    have g2 : ∀ i < n+3+1, dig p i = 1 + e (n+3) i := by
      intro i hi
      rw [g i hi, pas_add (n+3+1) (fun _ => 1), he i hi, hone i hi]; ring
    rw [val_congr g2] at x1 x2
    omega

end SobolSep
