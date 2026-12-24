/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! # Digit sequences and Pascal's matrix modulo 2

Digits are indexed from 0. `val m u` reads the digits `u 0, …, u (m-1)` as an integer, `u 0` being
the most significant one. `pas m` is multiplication by the `m × m` Pascal matrix `(j choose i)`
modulo 2. The file proves the block form of the matrix for sizes `2^v + L`, that it is an
involution, and that it exchanges the all-ones vector and the last unit vector in size `2^v`
(Lemma 3.1 of the paper). Lemma 3.2 of the paper is `step`, `step_xor`, `step_even`. -/
namespace SobolSep
open Finset

/-- `val m u` = integer with binary digits `u 0, …, u (m-1)`, most significant first. -/
def val : ℕ → (ℕ → ZMod 2) → ℕ
  | 0, _ => 0
  | m+1, u => 2 * val m u + (u m).val

/-- Pascal's (upper triangular) matrix mod 2 of size `m`, applied to `u`. Indices start at 0. -/
def pas (m : ℕ) (u : ℕ → ZMod 2) (i : ℕ) : ZMod 2 :=
  ∑ j ∈ range m, (j.choose i : ZMod 2) * u j

/-- unit vector -/
def e (k : ℕ) : ℕ → ZMod 2 := fun i => if i = k then 1 else 0

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
lemma zv (a : ZMod 2) : a.val < 2 := ZMod.val_lt a
lemma zaa (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma two : (2 : ZMod 2) = 0 := rfl

lemma val_succ (m u) : val (m+1) u = 2 * val m u + (u m).val := rfl

lemma val_lt (m : ℕ) (u) : val m u < 2 ^ m := by
  induction m with
  | zero => simp [val]
  | succ m ih => have := zv (u m); rw [val_succ, pow_succ]; omega

lemma val_congr {m : ℕ} {u w : ℕ → ZMod 2} (h : ∀ i < m, u i = w i) : val m u = val m w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [val_succ, val_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

lemma val_inj {m : ℕ} {u w : ℕ → ZMod 2} (h : val m u = val m w) : ∀ i < m, u i = w i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [val_succ, val_succ] at h
    have h1 := zv (u m); have h2 := zv (w m)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
    · exact ih (by omega) i h3
    · exact ZMod.val_injective 2 (by omega)

lemma val_add (a b : ℕ) (u) : val (a+b) u = val a u * 2^b + val b (fun j => u (a+j)) := by
  induction b with
  | zero => simp [val]
  | succ b ih => rw [← add_assoc, val_succ, val_succ, ih, pow_succ]; ring

lemma val_zero (m : ℕ) : val m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [val_succ, ih]; simp

lemma val_compl (m : ℕ) (u) : val m u + val m (fun i => 1 + u i) + 1 = 2^m := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    rw [val_succ, val_succ, pow_succ]
    have : (u m).val + (1 + u m).val = 1 := by
      rcases z2 (u m) with h | h <;> rw [h] <;> decide
    omega

lemma val_one (m : ℕ) : val m (fun _ => 1) + 1 = 2^m := by
  have := val_compl m (fun _ => 0)
  simpa [val_zero] using this

lemma val_flip (m : ℕ) (u) :
    val (m+1) (fun i => u i + e m i) + 2 * (u m).val = val (m+1) u + 1 := by
  rw [val_succ, val_succ, val_congr (w := u) (fun i hi => by simp [e, hi.ne])]
  have : (u m + e m m).val + 2 * (u m).val = (u m).val + 1 := by
    simp only [e, ite_true]
    rcases z2 (u m) with h | h <;> rw [h] <;> decide
  omega

lemma val_e (m : ℕ) : val (m+1) (e m) = 1 := by
  have := val_flip m (fun _ => 0)
  simpa [val_zero] using this

lemma val_small {a b : ℕ} {u} (h : val (a+b) u < 2^b) : ∀ i < a, u i = 0 := by
  rw [val_add] at h
  have : val a u = 0 := by
    by_contra h0
    have : 1 * 2^b ≤ val a u * 2^b := Nat.mul_le_mul_right _ (by omega)
    omega
  exact val_inj (w := fun _ => 0) (by rw [this, val_zero])

/-- Two consecutive integers: common prefix, then `01…1` against `10…0`. -/
lemma step {m : ℕ} {u w : ℕ → ZMod 2} (h : val m w = val m u + 1) :
    ∃ k < m, (∀ i < k, w i = u i) ∧ u k = 0 ∧ w k = 1 ∧
      ∀ i, k < i → i < m → u i = 1 ∧ w i = 0 := by
  induction m with
  | zero => simp [val] at h
  | succ m ih =>
    rw [val_succ, val_succ] at h
    rcases z2 (u m) with h1 | h1 <;> rcases z2 (w m) with h2 | h2 <;> rw [h1, h2] at h <;>
      simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] at h
    · omega
    · refine ⟨m, by omega, fun i hi => (val_inj (m := m) (by omega) i hi), h1, h2, ?_⟩
      intro i a b; omega
    · obtain ⟨k, hk, a, b, c, d⟩ := ih (by omega)
      refine ⟨k, by omega, a, b, c, fun i hi hi' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h3 | rfl
      · exact d i hi h3
      · exact ⟨h1, h2⟩
    · omega

/-- xor of consecutive integers is `0…01…1`. -/
lemma step_xor {m : ℕ} {u w : ℕ → ZMod 2} (h : val m w = val m u + 1) :
    ∃ k < m, ∀ i < m, u i + w i = if i < k then 0 else 1 := by
  obtain ⟨k, hk, a, b, c, d⟩ := step h
  refine ⟨k, hk, fun i hi => ?_⟩
  rcases lt_trichotomy i k with h1 | rfl | h1
  · rw [ite_eq_left h1, a i h1, zaa]
  · simp [b, c]
  · rw [ite_eq_right (by omega), (d i h1 hi).1, (d i h1 hi).2]; rfl

/-- If the smaller one is even, only the last digit changes. -/
lemma step_even {m : ℕ} {u w : ℕ → ZMod 2} (h : val (m+1) w = val (m+1) u + 1) (h0 : u m = 0) :
    ∀ i < m+1, u i + w i = e m i := by
  obtain ⟨k, hk, a, b, c, d⟩ := step h
  have : k = m := by
    by_contra hne
    have := (d m (by omega) (by omega)).1
    rw [h0] at this; exact absurd this (by decide)
  subst this
  intro i hi
  by_cases h1 : i = k
  · subst h1; simp [b, c, e]
  · rw [a i (by omega), zaa]; simp [e, h1]

/-! ### Pascal's matrix -/

lemma pas_congr {m : ℕ} {u w : ℕ → ZMod 2} (h : ∀ i < m, u i = w i) (i) : pas m u i = pas m w i :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

lemma pas_add (m : ℕ) (u w : ℕ → ZMod 2) (i) :
    pas m (fun j => u j + w j) i = pas m u i + pas m w i := by
  simp [pas, mul_add, sum_add_distrib]

lemma pas_smul (m : ℕ) (c : ZMod 2) (u : ℕ → ZMod 2) (i) :
    pas m (fun j => c * u j) i = c * pas m u i := by
  simp only [pas, mul_sum]; exact sum_congr rfl fun j _ => by ring

lemma pas_big {m i : ℕ} (u) (h : m ≤ i) : pas m u i = 0 :=
  sum_eq_zero fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; omega)]; simp

lemma pas_last (m : ℕ) (u) : pas (m+1) u m = u m := by
  have : pas (m+1) u m = pas m u m + (m.choose m : ZMod 2) * u m := sum_range_succ _ _
  rw [this, pas_big u le_rfl]; simp

lemma pas_ext {m n : ℕ} {u : ℕ → ZMod 2} (h : n ≤ m) (h0 : ∀ i, n ≤ i → i < m → u i = 0) (i) :
    pas m u i = pas n u i := by
  symm
  apply sum_subset (range_mono h)
  intro j hj hj'
  rw [h0 j (by simpa using hj') (by simpa using hj)]; simp

lemma choose_comp (i j m : ℕ) (hj : j < m) :
    ∑ k ∈ range m, (k.choose i : ZMod 2) * (j.choose k : ZMod 2) = if i = j then 1 else 0 := by
  have h1 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) + 1)^j = Polynomial.X ^ j := by
    congr 1
    rw [add_assoc, show (1 : Polynomial (ZMod 2)) + 1 = 0 from CharTwo.add_self_eq_zero 1, add_zero]
  have h2 := congrArg (fun p => Polynomial.coeff p i) h1
  simp only [Polynomial.coeff_X_pow] at h2
  rw [← h2, add_pow, Polynomial.finsetSum_coeff]
  have h3 : ∑ k ∈ range m, (k.choose i : ZMod 2) * (j.choose k : ZMod 2)
      = ∑ k ∈ range (j+1), (k.choose i : ZMod 2) * (j.choose k : ZMod 2) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (n := j) (by simpa using hk)]; simp
  rw [h3]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_add_one_pow]

/-- Pascal's matrix mod 2 is an involution. -/
lemma pas_pas {m i : ℕ} (u) (hi : i < m) : pas m (pas m u) i = u i := by
  have : pas m (pas m u) i
      = ∑ j ∈ range m, (∑ k ∈ range m, (k.choose i : ZMod 2) * (j.choose k : ZMod 2)) * u j := by
    simp only [pas, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [this, sum_congr rfl fun j hj => by rw [choose_comp i j m (mem_range.mp hj)]]
  simp [hi]

lemma choose_pow {v a : ℕ} (h0 : a ≠ 0) (h1 : a ≠ 2^v) : ((2^v).choose a : ZMod 2) = 0 := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [ZMod.natCast_eq_zero_iff]
    exact Nat.prime_two.dvd_choose_pow h0 h1
  · rw [Nat.choose_eq_zero_of_lt h]; simp

/-- Self-similarity of Pascal's matrix, upper right block. -/
lemma choose_lo {v i : ℕ} (j : ℕ) (hi : i < 2^v) :
    ((2^v + j).choose i : ZMod 2) = (j.choose i : ZMod 2) := by
  rw [Nat.add_choose_eq]
  push_cast
  rw [sum_eq_single (0, i)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = i := by simpa using hab
    have : a ≠ 0 := by rintro rfl; exact hne (by simp at hab'; simp [hab'])
    simp only
    rw [choose_pow this (by omega)]; simp
  · intro h; simp at h

/-- Self-similarity of Pascal's matrix, lower right block. -/
lemma choose_hi {v i j : ℕ} (hj : j < 2^v) :
    ((2^v + j).choose (2^v + i) : ZMod 2) = (j.choose i : ZMod 2) := by
  rw [Nat.add_choose_eq]
  push_cast
  rw [sum_eq_single (2^v, i)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = 2^v + i := by simpa using hab
    simp only
    by_cases ha : a = 0
    · subst ha; rw [Nat.choose_eq_zero_of_lt (n := j) (by omega)]; simp
    · have : a ≠ 2^v := by rintro rfl; exact hne (by simp at hab'; simp [hab'])
      rw [choose_pow ha this]; simp
  · intro h; simp at h

lemma pas_lo {v L i : ℕ} (u) (hi : i < 2^v) :
    pas (2^v + L) u i = pas (2^v) u i + pas L (fun j => u (2^v + j)) i := by
  simp only [pas, sum_range_add]
  congr 1
  exact sum_congr rfl fun j _ => by rw [choose_lo j hi]

lemma pas_hi {v L : ℕ} (i : ℕ) (u) (hL : L ≤ 2^v) :
    pas (2^v + L) u (2^v + i) = pas L (fun j => u (2^v + j)) i := by
  have : pas (2^v + L) u (2^v + i) = pas (2^v) u (2^v+i) +
      ∑ j ∈ range L, ((2^v + j).choose (2^v+i) : ZMod 2) * u (2^v+j) := by
    simp only [pas, sum_range_add]
  rw [this, pas_big u (by omega), zero_add]
  exact sum_congr rfl fun j hj => by rw [choose_hi (by have := mem_range.mp hj; omega)]

/-- `P 1 = e_last` for size a power of two. -/
lemma pas_one {v i : ℕ} (hi : i < 2^v) : pas (2^v) (fun _ => 1) i = e (2^v - 1) i := by
  have h : ∀ n, ∑ j ∈ range n, j.choose i = n.choose (i+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  have h2 : pas (2^v) (fun _ => 1) i = ((2^v).choose (i+1) : ZMod 2) := by
    rw [← h]; simp [pas]
  rw [h2]
  by_cases h3 : i = 2^v - 1
  · rw [show i + 1 = 2^v by omega]; simp [e, h3]
  · rw [choose_pow (by omega) (by omega)]; simp [e, h3]

lemma pas_e {v i : ℕ} (hi : i < 2^v) : pas (2^v) (e (2^v - 1)) i = 1 := by
  rw [← pas_congr (u := pas (2^v) (fun _ => 1)) (fun i hi => pas_one hi), pas_pas _ hi]

end SobolSep
