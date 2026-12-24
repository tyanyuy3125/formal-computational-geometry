/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Main

/-! # The separation radius

K. Suzuki's Theorem 1.1 (`N = 2^m`) is recovered from the ranges of `Block`, and the bounds
`1/(4N) < q < 2^(-3/4) N^(-3/4)` are proved for every `N ≥ 2` (Theorem 1.3 of the
paper). -/
namespace SobolSep
open Finset

/-- `ℓ^∞` separation radius of the first `N` points. -/
noncomputable def sep (N : ℕ) : ℝ := sInf (dists N) / 2

lemma sep_of {N : ℕ} {d : ℝ} (h : IsLeast (dists N) d) : sep N = d / 2 := by
  rw [sep, h.csInf_eq]

lemma least_small {N c : ℕ} (hN : N ≤ 4) (h1 : ∃ q < N, ∃ p < q, D 3 p q = c)
    (h2 : ∀ q < N, ∀ p < q, c ≤ D 3 p q) : IsLeast (dists N) ((c:ℝ)/2^3) := by
  constructor
  · obtain ⟨q, hq, p, hp, h⟩ := h1
    exact ⟨p, q, hp, hq, (dist_of (by omega) (by omega) h).symm⟩
  · rintro _ ⟨p, q, a, b, rfl⟩
    exact dist_ge (by omega) (by omega) (by rw [near_iff, not_lt]; exact h2 q b p a)

lemma sep_two : sep 2 = 1/4 := by
  rw [sep_of (least_small (c := 4) (by norm_num) (by decide) (by decide))]; norm_num
lemma sep_three : sep 3 = 1/8 := by
  rw [sep_of (least_small (c := 2) (by norm_num) (by decide) (by decide))]; norm_num
lemma sep_four : sep 4 = 1/8 := by
  rw [sep_of (least_small (c := 2) (by norm_num) (by decide) (by decide))]; norm_num

/-- Suzuki's Theorem 1.1, case `m = 2^v`. -/
theorem suzuki_1_1_a (v : ℕ) : sep (2^(2^v)) = 1 / 2^(2^v+1) := by
  rcases Nat.lt_or_ge v 2 with h | h
  · interval_cases v
    · rw [show 2^(2^0) = 2 from rfl, sep_two]; norm_num
    · rw [show 2^(2^1) = 4 from rfl, sep_four]; norm_num
  · have hV := four_le h
    have h1 := pow_half (L := 2^v) (by omega)
    have h2 : 2 ≤ 2^(2^v-1) := pow_two_le (by omega)
    have h3 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
    rw [sep_of ((Block.i v h).isLeast (by omega) (by omega)), pow_succ]; field_simp

/-- Suzuki's Theorem 1.1, case `m = 2^v - 1`, `v ≥ 1`. -/
theorem suzuki_1_1_b {v : ℕ} (hv : 1 ≤ v) : sep (2^(2^v-1)) = 1 / 2^(2^v) := by
  rcases Nat.lt_or_ge v 2 with h | h
  · obtain rfl : v = 1 := by omega
    rw [show 2^(2^1-1) = 2 from rfl, sep_two]; norm_num
  · obtain ⟨u, rfl⟩ : ∃ u, v = u+1 := ⟨v-1, by omega⟩
    have h2 : 2 ≤ 2^(2^u) := pow_two_le Nat.one_le_two_pow
    have h3 : 0 < 2^(2^(u+1)-1) := by positivity
    rw [sep_of ((Block.ii u (by omega)).isLeast (by omega) (by omega))]; ring

/-- Suzuki's Theorem 1.1, remaining `m = 2^v + 2^w + c`. -/
theorem suzuki_1_1_c {v w c : ℕ} (hwv : w < v) (hc : c < 2^w) (hne : 2^v+2^w+c+1 ≠ 2^(v+1)) :
    sep (2^(2^v+2^w+c)) = 1 / 2^(2^v+2^w) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · obtain rfl : c = 0 := by simpa using hc
    have hv : 2 ≤ v := by
      by_contra h
      obtain rfl : v = 1 := by omega
      exact hne rfl
    have h1 := pow_half (L := 2^v) Nat.one_le_two_pow
    have h2 : 2 ≤ 2^(2^v-1) := pow_two_le (by have := four_le hv; omega)
    have h3 : 2^(2^v+1) = 2 * 2^(2^v) := by ring
    have a1 : 2^(2^v-1) + 2 ≤ 2^(2^v+1) := by rw [h3]; omega
    have a2 : 2^(2^v+1) ≤ 2^(2^v+1) + 4 := Nat.le_add_right _ _
    simp only [pow_zero, add_zero]
    rw [sep_of ((Block.i v hv).isLeast a1 a2), pow_succ]
    field_simp
  · have hW := pow_two_le hw
    have e1 : 2^(w+1) = 2^w+2^w := by ring
    have h0 : 0 < 2^(2^v) := by positivity
    have hV : 0 < 2^v := by positivity
    have l1 : 2^(2^v+2^w) ≤ 2^(2^v+2^w+c) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2^(2^v) < 2^(2^v+2^w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rcases Nat.lt_or_ge (w+1) v with h | h
    · have l2 : 2^(2^v+2^w+c) ≤ 2^(2^v+2^(w+1)-1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have l3 := pow_half (L := 2^v+2^(w+1)) (by omega)
      have l4 : 2^(2^v) ≤ 2^(2^v+2^(w+1)-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [sep_of ((Block.iv v w hw h).isLeast (by omega) (by omega))]; ring
    · obtain rfl : v = w+1 := by omega
      have e2 : 2^(w+1+1) = 2^(w+1)+2^(w+1) := by ring
      have e3 : 2^(w+2) = 2^(w+1)+2^(w+1) := by ring
      have l2 : 2^(2^(w+1)+2^w+c) ≤ 2^(2^(w+2)-1-1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have l3 := pow_half (L := 2^(w+2)-1) (by omega)
      have l4 : 2^(2^(w+1)) ≤ 2^(2^(w+2)-1-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [sep_of ((Block.iv' w hw).isLeast (by omega) (by omega))]; ring

lemma cube_mono {N hi : ℕ} (h : N ≤ hi) {d : ℝ} : (N:ℝ)^3 * d^4 ≤ (hi:ℝ)^3 * d^4 := by
  gcongr

/-- `N^3 d^4 < 2` on every block. -/
lemma Block.upper {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) : (hi:ℝ)^3 * d^4 < 2 := by
  cases h with
  | i v hv =>
    have hM : (16:ℝ) ≤ 2^(2^v) := by
      calc (16:ℝ) = 2^4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (four_le hv)
    push_cast
    rw [pow_succ (2:ℝ) (2^v)]
    generalize (2:ℝ)^(2^v) = M at *
    rw [div_pow, one_pow, mul_one_div, div_lt_iff₀ (by positivity)]
    have : (M*2+4)^3 ≤ (3*M)^3 := by gcongr; linarith
    nlinarith [pow_pos (show (0:ℝ) < M by linarith) 3]
  | iii v hv =>
    have hM : (16:ℝ) ≤ 2^(2^v) := by
      calc (16:ℝ) = 2^4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (four_le hv)
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
    push_cast
    rw [pow_add (2:ℝ) (2^v) 2]
    generalize (2:ℝ)^(2^v) = M at *
    rw [show (M*2^2 - M)^3 * (3/(M*2^2))^4 = 2187/(256*M) by field_simp; ring,
      div_lt_iff₀ (by positivity)]
    linarith
  | iv v w hw hwv =>
    have hW : (4:ℝ) ≤ 2^(2^w) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (pow_two_le hw)
    have hMW : ((2:ℝ)^(2^w))^4 ≤ 2^(2^v) := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ (by norm_num) ?_
      calc 2^w*4 = 2^(w+2) := by ring
        _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : ((2^(2^v+2^(w+1)) - 2^(2^v) : ℕ) : ℝ) ≤ 2^(2^v) * (2^(2^w))^2 := by
      calc ((2^(2^v+2^(w+1)) - 2^(2^v) : ℕ) : ℝ) ≤ ((2^(2^v+2^(w+1)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le _ _
        _ = _ := by push_cast; rw [pow_add, pow_succ 2 w, pow_mul]
    have hH0 : (0:ℝ) ≤ ((2^(2^v+2^(w+1)) - 2^(2^v) : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((2^(2^v+2^(w+1)) - 2^(2^v) : ℕ) : ℝ) = H at *
    rw [pow_add (2:ℝ) (2^v) (2^w)]
    generalize (2:ℝ)^(2^v) = M at *
    generalize (2:ℝ)^(2^w) = W at *
    have hM : 0 < M := lt_of_lt_of_le (by positivity) hMW
    calc _ ≤ (M*W^2)^3 * (2/(M*W))^4 := by gcongr
      _ = 16*W^2/M := by field_simp; ring
      _ < 2 := by
        rw [div_lt_iff₀ hM]
        have : (16:ℝ) ≤ W^2 := by nlinarith
        nlinarith [pow_pos (show (0:ℝ) < W by linarith) 2]
  | iv' w hw =>
    have hW : (4:ℝ) ≤ 2^(2^w) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (pow_two_le hw)
    have hlt : ((2^(2^(w+2)-1) - 2^(2^(w+1)) : ℕ) : ℝ) < (2^(2^w))^4 / 2 := by
      have h1 := pow_half (L := 2^(w+2)) Nat.one_le_two_pow
      have h2 : 0 < 2^(2^(w+1)) := by positivity
      have h3 : 0 < 2^(2^(w+2)-1) := by positivity
      have h4 : (2^(2^(w+2)-1) - 2^(2^(w+1))) * 2 < 2^(2^(w+2)) := by omega
      rw [lt_div_iff₀ (by norm_num), ← pow_mul, show 2^w*4 = 2^(w+2) by ring]
      exact_mod_cast h4
    have hH0 : (0:ℝ) ≤ ((2^(2^(w+2)-1) - 2^(2^(w+1)) : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((2^(2^(w+2)-1) - 2^(2^(w+1)) : ℕ) : ℝ) = H at *
    rw [pow_add (2:ℝ) (2^(w+1)) (2^w), pow_succ 2 w, pow_mul]
    generalize (2:ℝ)^(2^w) = W at *
    have hW0 : 0 < W := by linarith
    have h5 : H^3 < (W^4/2)^3 := by gcongr
    have h6 : 0 < (2/(W^2*W))^4 := by positivity
    have h7 : (W^4/2)^3 * (2/(W^2*W))^4 = 2 := by field_simp
    calc H^3 * (2/(W^2*W))^4 < (W^4/2)^3 * (2/(W^2*W))^4 := mul_lt_mul_of_pos_right h5 h6
      _ = 2 := h7
  | ii v hv =>
    have hM : (4:ℝ) ≤ 2^(2^v) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (pow_two_le hv)
    have hE : ((2^(2^(v+1)-1) + 1 : ℕ) : ℝ) = (2^(2^v))^2 / 2 + 1 := by
      have h1 := pow_half (L := 2^(v+1)) Nat.one_le_two_pow
      have h2 : ((2^(2^(v+1)) : ℕ) : ℝ) = 2 * ((2^(2^(v+1)-1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      rw [← pow_mul, show 2^v*2 = 2^(v+1) by ring, h2]; ring
    rw [hE, pow_succ 2 v, pow_mul]
    generalize (2:ℝ)^(2^v) = M at *
    have hM2 : 16 ≤ M^2 := by nlinarith
    generalize M^2 = K at *
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (K/2+1)^3 ≤ K^3 := by gcongr; linarith
    nlinarith [pow_pos (show (0:ℝ) < K by linarith) 3]

/-- `N d > 1/2` on every block. -/
lemma Block.lower' {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) : 1/2 < (lo:ℝ) * d := by
  cases h with
  | i v hv =>
    have h1 := pow_half (L := 2^v) Nat.one_le_two_pow
    have h2 : ((2^(2^v) : ℕ) : ℝ) = 2 * ((2^(2^v-1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    rw [h2, mul_one_div, lt_div_iff₀ (by positivity)]; linarith
  | iii v hv =>
    push_cast
    rw [pow_add, pow_add, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have : (0:ℝ) < 2^(2^v) := by positivity
    linarith
  | iv v w hw hwv =>
    rw [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))]
    push_cast
    have hW : (4:ℝ) ≤ 2^(2^w) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (pow_two_le hw)
    have : (0:ℝ) < 2^(2^v) := by positivity
    rw [pow_add, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith
  | iv' w hw =>
    rw [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))]
    push_cast
    have hW : (4:ℝ) ≤ 2^(2^w) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (pow_two_le hw)
    have : (0:ℝ) < 2^(2^(w+1)) := by positivity
    rw [pow_add, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith
  | ii v hv =>
    have hV := pow_two_le hv
    have e1 : 2^(v+1) = 2^v+2^v := by ring
    rw [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
    have h1 := pow_half (L := 2^(v+1)) Nat.one_le_two_pow
    have h2 : ((2^(2^(v+1)) : ℕ) : ℝ) = 2 * ((2^(2^(v+1)-1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (2:ℝ)^(2^(v+1)) = 2^(2^v) * 2^(2^v) := by rw [e1, pow_add]
    have hM : (4:ℝ) ≤ 2^(2^v) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hV
    push_cast at h2 ⊢
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith

lemma Block.pos {lo hi pc : ℕ} {d : ℝ} (h : Block lo hi pc d) : 0 < d := by
  cases h <;> positivity

theorem sep_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sep N := by
  rcases Nat.lt_or_ge N 5 with h | h
  · interval_cases N
    · rw [sep_two]; norm_num
    · rw [sep_three]; norm_num
    · rw [sep_four]; norm_num
  · obtain ⟨lo, hi, pc, d, b, -, -, l⟩ := min_dist_every_N h
    rw [sep_of l]; have := b.pos; positivity

/-- For every `N ≥ 2`: `N^3 q^4 < 1/8`, i.e. `q < 2^{-3/4} N^{-3/4}` (Suzuki has this constant for
`N ≥ 64`, with `≤`). The constant is optimal, see `Asymptotics`. -/
theorem sep_upper {N : ℕ} (hN : 2 ≤ N) : (N:ℝ)^3 * sep N ^ 4 < 1/8 := by
  rcases Nat.lt_or_ge N 5 with h | h
  · interval_cases N
    · rw [sep_two]; norm_num
    · rw [sep_three]; norm_num
    · rw [sep_four]; norm_num
  · obtain ⟨lo, hi, pc, d, b, -, h2, l⟩ := min_dist_every_N h
    rw [sep_of l]
    have := (cube_mono h2 (d := d)).trans_lt b.upper
    rw [div_pow, ← mul_div_assoc]; linarith

/-- For every `N ≥ 2`: `q > 1/(4N)`. -/
theorem sep_lower {N : ℕ} (hN : 2 ≤ N) : 1/4 < (N:ℝ) * sep N := by
  rcases Nat.lt_or_ge N 5 with h | h
  · interval_cases N
    · rw [sep_two]; norm_num
    · rw [sep_three]; norm_num
    · rw [sep_four]; norm_num
  · obtain ⟨lo, hi, pc, d, b, h1, -, l⟩ := min_dist_every_N h
    rw [sep_of l]
    have h3 := b.lower'
    have h4 : (lo:ℝ) * d ≤ N * d := by have := b.pos; gcongr
    linarith

end SobolSep
