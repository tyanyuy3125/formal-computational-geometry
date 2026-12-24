/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Sobol

/-! # Distances of the candidate pairs (i), (ii), (iv)

The equalities are part of K. Suzuki's Theorem 4.1 (arXiv 2508.14803). The computation here uses the
block form of Pascal's matrix. -/
namespace SobolSep
open Finset

/-- digits of `A * 2^V + B`, `B < 2^V` -/
lemma dig_low {V A B i : ℕ} (hB : B < 2^V) (hi : i < V) : dig (2^V*A+B) i = dig B i := by
  rw [← dig_mod hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hB]
lemma dig_high {V A B : ℕ} (hB : B < 2^V) : hi V (dig (2^V*A+B)) = dig A := by
  rw [hi_dig, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hB, add_zero]

lemma dig_high' {V A B : ℕ} (hB : B < 2^V) (j) : dig (2^V*A+B) (V+j) = dig A j :=
  congrFun (dig_high hB) j

/-- `x` and `y` values of an index split into low and high digits. -/
lemma val_split {v L A B : ℕ} (hL : L ≤ 2^v) (hB : B < 2^(2^v)) :
    val (2^v+L) (dig (2^(2^v)*A+B)) = val (2^v) (dig B) * 2^L + val L (dig A) ∧
    val (2^v+L) (pas (2^v+L) (dig (2^(2^v)*A+B))) =
      val (2^v) (fun i => pas (2^v) (dig B) i + pas L (dig A) i) * 2^L + val L (pas L (dig A)) := by
  constructor
  · rw [val_add, val_congr (m := 2^v) (fun i hi => dig_low hB hi),
      val_congr (m := L) (fun j _ => dig_high' hB j)]
  · rw [val_add, val_congr (m := L) (w := pas L (dig A)) (fun i _ => by
      rw [pas_hi _ _ hL, pas_congr (fun j _ => dig_high' hB j)])]
    congr 2
    refine val_congr fun i hi' => ?_
    rw [pas_lo _ hi', pas_congr (fun j hj => dig_low hB hj),
      pas_congr (m := L) (fun j _ => dig_high' hB j)]

lemma dig_zero (i) : dig 0 i = 0 := by simp [dig]
lemma pas_zero (m i) : pas m (dig 0) i = 0 := by simp [pas, dig_zero]
lemma val_dig0 (m) : val m (dig 0) = 0 := by
  rw [val_congr (w := fun _ => 0) (fun i _ => dig_zero i), val_zero]

lemma val_dpow {m : ℕ} (hm : 0 < m) : val m (dig (2^(m-1))) = 1 := by
  rw [val_congr (w := e (m-1)) (fun i _ => dig_pow _ i)]
  have := val_e (m-1); rwa [show m-1+1 = m by omega] at this
lemma val_e' {m : ℕ} (hm : 0 < m) : val m (e (m-1)) = 1 := by
  have := val_e (m-1); rwa [show m-1+1 = m by omega] at this

lemma cand_iv {v w : ℕ} (hwv : w < v) :
    D (2^v+2^w) (2^(2^v+2^w-1) + 2^(2^v-1)) (2^(2^v+2^w) - 2^(2^v)) = 2 := by
  have hW : 0 < 2^w := by positivity
  have hWV : 2^w < 2^v := Nat.pow_lt_pow_right (by norm_num) hwv
  have hp : 2^(2^v+2^w-1) + 2^(2^v-1) = 2^(2^v) * 2^(2^w-1) + 2^(2^v-1) := by
    rw [← pow_add, Nat.add_sub_assoc hW]
  have hq : 2^(2^v+2^w) - 2^(2^v) = 2^(2^v) * (2^(2^w)-1) + 0 := by
    rw [pow_add, Nat.mul_sub, mul_one, add_zero]
  obtain ⟨p1, p2⟩ := val_split (v := v) (L := 2^w) (A := 2^(2^w-1)) (B := 2^(2^v-1)) hWV.le
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  obtain ⟨q1, q2⟩ := val_split (v := v) (L := 2^w) (A := 2^(2^w)-1) (B := 0) hWV.le (by positivity)
  have o1 := val_one (2^w)
  have hsplit : 2^v = 2^w + (2^v-2^w) := by omega
  have hpow : 2^(2^v) = 2^(2^v-2^w) * 2^(2^w) := by rw [← pow_add]; congr 1; omega
  have a1 : ∀ i < 2^w, pas (2^w) (dig (2^(2^w-1))) i = 1 := fun i hi => by
    rw [pas_congr (w := e (2^w-1)) (fun j _ => dig_pow _ j), pas_e hi]
  have a2 : ∀ i < 2^w, pas (2^w) (dig (2^(2^w)-1)) i = e (2^w-1) i := fun i hi => by
    rw [pas_congr (w := fun _ => 1) (fun j hj => dig_ones hj), pas_one hi]
  have a3 : ∀ i < 2^v, pas (2^v) (dig (2^(2^v-1))) i = 1 := fun i hi => by
    rw [pas_congr (w := e (2^v-1)) (fun j _ => dig_pow _ j), pas_e hi]
  have b1 : val (2^v) (fun i => pas (2^v) (dig (2^(2^v-1))) i + pas (2^w) (dig (2^(2^w-1))) i) + 1
      = 2^(2^v-2^w) := by
    rw [hsplit, val_add, ← hsplit, val_congr (m := 2^w) (w := fun _ => 0), val_zero,
      val_congr (m := 2^v-2^w) (w := fun _ => 1), zero_mul, zero_add, val_one]
    · intro j hj; rw [a3 _ (by omega), pas_big _ (by omega), add_zero]
    · intro j hj; rw [a3 _ (by omega), a1 j hj]; rfl
  have b2 : val (2^v) (fun i => pas (2^v) (dig 0) i + pas (2^w) (dig (2^(2^w)-1)) i)
      = 2^(2^v-2^w) := by
    rw [hsplit, val_add, ← hsplit, val_congr (m := 2^w) (w := e (2^w-1)),
      val_congr (m := 2^v-2^w) (w := fun _ => 0), val_zero, val_e' hW, one_mul, add_zero]
    · intro j hj; rw [pas_zero, pas_big _ (by omega), add_zero]
    · intro j hj; rw [pas_zero, a2 j hj, zero_add]
  rw [val_dpow (by omega), val_dpow hW] at p1
  rw [val_dig0, val_congr (m := 2^w) (w := fun _ => 1) (fun j hj => dig_ones hj)] at q1
  rw [val_congr (m := 2^w) a1] at p2
  rw [val_congr (m := 2^w) a2, b2, val_e' hW] at q2
  rw [← hp] at p1 p2
  rw [← hq] at q1 q2
  unfold D
  rw [p1, p2, q1, q2, ← hpow]
  have c1 : 2^(2^v) = val (2^v) (fun i => pas (2^v) (dig (2^(2^v-1))) i
      + pas (2^w) (dig (2^(2^w-1))) i) * 2^(2^w) + 2^(2^w) := by
    rw [hpow, ← b1]; ring
  unfold Nat.dist
  omega

lemma cand_ii (v : ℕ) (hv : 1 ≤ v) :
    D (2^v+2^v) (2^(2^v-1)) (2^(2^v+2^v-1) - 2^(2^v)) = 2 := by
  have hV := pow_two_le hv
  have hp : 2^(2^v-1) = 2^(2^v) * 0 + 2^(2^v-1) := by simp
  have hq : 2^(2^v+2^v-1) - 2^(2^v) = 2^(2^v) * (2^(2^v-1)-1) + 0 := by
    rw [Nat.mul_sub, mul_one, add_zero, ← pow_add, Nat.add_sub_assoc (by omega)]
  obtain ⟨p1, p2⟩ := val_split (v := v) (L := 2^v) (A := 0) (B := 2^(2^v-1)) le_rfl
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  obtain ⟨q1, q2⟩ := val_split (v := v) (L := 2^v) (A := 2^(2^v-1)-1) (B := 0) le_rfl (by positivity)
  have o1 := val_one (2^v)
  have o2 := val_flip' (L := 2^v) (by omega) (fun _ => 1)
  have o3 : (1 : ZMod 2).val = 1 := rfl
  simp only [o3] at o2
  have a0 : ∀ i < 2^v, dig (2^(2^v-1)-1) i = 1 + e (2^v-1) i := by
    intro i hi
    by_cases h : i < 2^v-1
    · rw [dig_ones h]; simp [e]; omega
    · have h : i = 2^v-1 := by omega
      subst h
      rw [dig_big (m := 2^v-1) (by have : 0 < 2^(2^v-1) := by positivity
                                   omega) le_rfl]
      simp [e]; rfl
  have a2 : ∀ i < 2^v, pas (2^v) (dig (2^(2^v-1)-1)) i = 1 + e (2^v-1) i := fun i hi => by
    rw [pas_congr a0, pas_add (2^v) (fun _ => 1), pas_one hi, pas_e hi, add_comm]
  have a3 : ∀ i < 2^v, pas (2^v) (dig (2^(2^v-1))) i = 1 := fun i hi => by
    rw [pas_congr (w := e (2^v-1)) (fun j _ => dig_pow _ j), pas_e hi]
  rw [val_dpow (by omega), val_dig0] at p1
  rw [val_dig0, val_congr (m := 2^v) a0] at q1
  rw [val_congr (m := 2^v) (w := fun _ => 1) (fun i hi => by rw [a3 i hi, pas_zero, add_zero]),
    val_congr (m := 2^v) (w := fun _ => 0) (fun i _ => pas_zero _ i), val_zero] at p2
  rw [val_congr (m := 2^v) (w := fun i => 1 + e (2^v-1) i)
      (fun i hi => by rw [a2 i hi, pas_zero, zero_add]), val_congr (m := 2^v) a2] at q2
  rw [← hp] at p1 p2
  rw [← hq] at q1 q2
  unfold D
  rw [p1, p2, q1, q2]
  have hM := pow_two_le (v := 2^v) (by omega)
  generalize val (2^v) (fun i => 1 + e (2^v-1) i) = X at *
  generalize val (2^v) (fun _ => 1) = Y at *
  generalize 2^(2^v) = M at *
  obtain ⟨X', rfl⟩ : ∃ k, M = k + 2 := ⟨M-2, by omega⟩
  have : X = X' := by omega
  subst this
  have : Y = X + 1 := by omega
  subst this
  have e1 : (X+1)*(X+2) = X*(X+2) + X + 2 := by ring
  unfold Nat.dist
  omega

lemma cand_i {u : ℕ} (hu : 1 ≤ u) : D (2^u) 1 (2^(2^u-1)+1) = 1 := by
  have hV := pow_two_le hu
  have he := fun i => @pas_e u i
  obtain ⟨n, hn⟩ : ∃ n, 2^u = n + 1 + 1 := ⟨2^u-2, by omega⟩
  rw [hn] at he ⊢
  simp only [Nat.add_sub_cancel] at he ⊢
  have hpos : 2 ≤ 2^(n+1) := pow_two_le (by omega)
  have d1 : ∀ i < n+1+1, dig 1 i = e 0 i := fun i _ => by
    rw [show (1:ℕ) = 2^0 from rfl, dig_pow]
  have dq : ∀ i < n+1+1, dig (2^(n+1)+1) i = e 0 i + e (n+1) i := by
    intro i hi
    have : (2^(n+1)+1).testBit i = (decide (i = 0) || decide (i = n+1)) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [Nat.testBit_two_pow_add_gt h]
        have : (1:ℕ).testBit i = decide (i = 0) := by
          rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
        rw [this]; simp [h.ne]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; simp
    unfold dig; rw [this]
    by_cases h0 : i = 0
    · subst h0; simp [e]
    · by_cases h1 : i = n+1 <;> simp [e, h0, h1]
  have pq : ∀ i < n+1+1, pas (n+1+1) (dig (2^(n+1)+1)) i = 1 + e 0 i := by
    intro i hi; rw [pas_congr dq, pas_add, pas_e0, he i hi, add_comm]
  have p1 : ∀ i < n+1+1, pas (n+1+1) (dig 1) i = e 0 i := by
    intro i hi; rw [pas_congr d1, pas_e0]
  have v0 := val_e0 (n+1)
  have f1 := val_flip (n+1) (e 0)
  have e00 : e 0 (n+1) = 0 := by simp [e]
  rw [e00] at f1
  have f2 := val_compl (n+1+1) (e 0)
  have e1 : 2^(n+1+1) = 2 * 2^(n+1) := by ring
  unfold D
  rw [val_congr d1, val_congr dq, val_congr pq, val_congr p1]
  simp only [ZMod.val_zero] at f1
  unfold Nat.dist
  omega

end SobolSep
