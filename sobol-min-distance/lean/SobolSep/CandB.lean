/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.CandA

/-! # Distance of the candidate pairs (iii)

The equality is part of K. Suzuki's Theorem 4.1 (arXiv 2508.14803). -/
namespace SobolSep
open Finset

lemma cand_iii {v : ℕ} (hv : 2 ≤ v) :
    D (2^v+2) (2^(2^v+1) - 8) (2^(2^v+1) + 4) = 3 := by
  have hV : 4 ≤ 2^v := by calc 4 = 2^2 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  obtain ⟨n, hn⟩ : ∃ n, 2^v = 3 + (n + 1) := ⟨2^v-4, by omega⟩
  have hM : 2^(2^v) = 8 * 2^(n+1) := by rw [hn, pow_add]; norm_num
  have hn0 : 2 ≤ 2^(n+1) := pow_two_le (by omega)
  have hp : 2^(2^v+1) - 8 = 2^(2^v) * 1 + (2^(2^v) - (7+1)) := by rw [pow_succ]; omega
  have hq : 2^(2^v+1) + 4 = 2^(2^v) * 2 + 2^2 := by rw [pow_succ]; norm_num
  obtain ⟨p1, p2⟩ := val_split (v := v) (L := 2) (A := 1) (B := 2^(2^v) - (7+1)) (by omega) (by omega)
  obtain ⟨q1, q2⟩ := val_split (v := v) (L := 2) (A := 2) (B := 2^2) (by omega) (by omega)
  have dp : ∀ i < 2^v, dig (2^(2^v)-(7+1)) i = 1 + if i < 3 then 1 else 0 := by
    intro i hi
    unfold dig
    rw [Nat.testBit_two_pow_sub_succ (show 7 < 2^(2^v) by omega),
      show 7 = 2^3-1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 3 <;> simp [h, hi]
    rfl
  have pp : ∀ i < 2^v, pas (2^v) (dig (2^(2^v)-(7+1))) i = e (2^v-1) i + if i < 3 then 1 else 0 := by
    intro i hi
    rw [pas_congr dp, pas_add (2^v) (fun _ => 1), pas_one hi]
    congr 1
    rw [pas_ext (n := 3) (by omega) (fun j h _ => by simp; omega)]
    by_cases h : i < 3
    · rw [ite_eq_left h]
      interval_cases i <;> decide
    · rw [pas_big _ (by omega), ite_eq_right h]
  have pq : ∀ i < 2^v, pas (2^v) (dig (2^2)) i = if i = 0 ∨ i = 2 then 1 else 0 := by
    intro i hi
    rw [pas_ext (n := 3) (by omega) (fun j h _ => by rw [dig_pow]; simp [e]; omega)]
    by_cases h : i < 3
    · interval_cases i <;> decide
    · rw [pas_big _ (by omega), ite_eq_right (by omega)]
  have k1 : val (2^v) (dig (2^(2^v)-(7+1))) + 1 = 2^(n+1) := by
    rw [val_congr dp, hn, val_add, val_congr (m := n+1) (w := fun _ => 1) (fun i _ => by simp)]
    rw [show val 3 (fun i => (1:ZMod 2) + if i < 3 then 1 else 0) = 0 by decide, zero_mul, zero_add,
      val_one]
  have k2 : val (2^v) (dig (2^2)) = 2^(n+1) := by
    rw [hn, val_add, val_congr (m := n+1) (w := fun _ => 0)
      (fun i _ => by rw [dig_pow]; simp [e]; omega), val_zero,
      show val 3 (dig (2^2)) = 1 by decide]; simp
  have k3 : val (2^v) (fun i => pas (2^v) (dig (2^(2^v)-(7+1))) i + pas 2 (dig 1) i)
      = 3 * 2^(n+1) + 1 := by
    rw [val_congr (w := fun i => e (2^v-1) i + (if i < 3 then 1 else 0) + pas 2 (dig 1) i)
      (fun i hi => by rw [pp i hi]), hn, val_add,
      val_congr (m := n+1) (w := e n) (fun i _ => by
        rw [pas_big _ (by omega)]; simp [e]), val_e,
      val_congr (m := 3) (w := fun i => (if i < 3 then 1 else 0) + pas 2 (dig 1) i) (fun i hi => by
        simp [e, hi]; omega)]
    rw [show val 3 (fun i => (if i < 3 then 1 else 0) + pas 2 (dig 1) i) = 3 by decide]
  have k4 : val (2^v) (fun i => pas (2^v) (dig (2^2)) i + pas 2 (dig 2) i) = 3 * 2^(n+1) := by
    rw [val_congr (w := fun i => (if i = 0 ∨ i = 2 then 1 else 0) + pas 2 (dig 2) i)
      (fun i hi => by rw [pq i hi]), hn, val_add,
      val_congr (m := n+1) (w := fun _ => 0) (fun i _ => by
        rw [pas_big _ (by omega)]; simp; omega), val_zero]
    rw [show val 3 (fun i => (if i = 0 ∨ i = 2 then 1 else 0) + pas 2 (dig 2) i) = 3 by decide,
      add_zero]
  rw [k3, show val 2 (pas 2 (dig 1)) = 2 by decide] at p2
  rw [k4, show val 2 (pas 2 (dig 2)) = 3 by decide] at q2
  rw [show val 2 (dig 1) = 2 by decide] at p1
  rw [k2, show val 2 (dig 2) = 1 by decide] at q1
  unfold D
  rw [hp, hq, p1, p2, q1, q2]
  unfold Nat.dist
  omega

end SobolSep
