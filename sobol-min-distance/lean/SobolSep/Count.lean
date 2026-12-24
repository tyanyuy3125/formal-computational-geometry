/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Table

/-! # The number of drops of the minimum distance

`numDrops x N` is the number of `n` with `2 ≤ n < N` and `minDist x (n + 1) < minDist x n`, the
`D(N)` of the paper. `numDrops_blockEnd` gives its value at the end of every row (e), and
`numDrops_isBigO` is Corollary 1.4 of the paper. -/
namespace SobolMinDistance
open Filter Asymptotics

open Classical in
/-- The number of strict decreases in `minDist x 2, minDist x 3, …, minDist x N`. -/
noncomputable def numDrops (x : ℕ → ℝ × ℝ) (N : ℕ) : ℕ :=
  ((Finset.Ico 2 N).filter fun n => minDist x (n + 1) < minDist x n).card

lemma numDrops_mono (x : ℕ → ℝ × ℝ) : Monotone (numDrops x) := by
  intro a b h
  unfold numDrops
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl h))

lemma numDrops_succ (x : ℕ → ℝ × ℝ) {n : ℕ} (hn : 2 ≤ n) :
    numDrops x (n + 1) = numDrops x n + if minDist x (n + 1) < minDist x n then 1 else 0 := by
  classical
  unfold numDrops
  rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The number of drops does not change inside a row. -/
lemma Row.numDrops_eq {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {lo hi : ℕ} {d : ℝ} (h : Row lo hi d)
    {N : ℕ} (h1 : lo ≤ N) (h2 : N ≤ hi) : numDrops x N = numDrops x lo := by
  induction N, h1 using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have := h.two_le
    rw [numDrops_succ x (by omega), ih (by omega), minDist_eq hx h (by omega) h2,
      minDist_eq hx h hn (by omega)]
    simp

/-- From the end of a row to the end of the next one the number of drops increases by 1. -/
lemma Row.numDrops_succ {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {e hi : ℕ} {d : ℝ}
    (h : Row (e + 1) hi d) (he : 2 ≤ e) (hle : e + 1 ≤ hi) :
    numDrops x hi = numDrops x e + 1 := by
  have hd := h.drop_before hx (by omega)
  rw [Nat.add_sub_cancel] at hd
  rw [h.numDrops_eq hx hle le_rfl, SobolMinDistance.numDrops_succ x he, ite_eq_left hd]

/-- The end of the row (e) with parameter `v`; the next row is (a) with parameter `v + 1`. -/
def blockEnd (v : ℕ) : ℕ := 2 ^ (2 ^ (v + 1) - 1) + 1

/-- The rows with parameter `v` contribute `v + 2` drops. -/
lemma numDrops_blockEnd_succ {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {u : ℕ} (hu : 1 ≤ u) :
    numDrops x (blockEnd (u + 1)) = numDrops x (blockEnd u) + (u + 3) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hV : 4 ≤ 2 ^ (v + 2) := SobolSep.four_le (by omega)
  have hX : 2 ^ 4 ≤ 2 ^ 2 ^ (v + 2) := Nat.pow_le_pow_right (by norm_num) hV
  -- row (a)
  have ha : numDrops x (2 ^ (2 ^ (v + 2) + 1) + 4) = numDrops x (blockEnd (v + 1)) + 1 := by
    have h1 : 2 ^ (2 ^ (v + 2) - 1) ≤ 2 ^ (2 ^ (v + 2) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (2 ^ (v + 2) - 1) := Nat.one_le_two_pow
    exact (Row.a (v + 2) (by omega)).numDrops_succ hx (e := 2 ^ (2 ^ (v + 2) - 1) + 1)
      (by omega) (by omega)
  -- rows (b) and (c)
  have hc : ∀ w, w ≤ v → numDrops x (2 ^ (2 ^ (v + 2) + 2 ^ (w + 1)) - 2 ^ 2 ^ (v + 2)) =
      numDrops x (blockEnd (v + 1)) + (w + 2) := by
    intro w
    induction w with
    | zero =>
      intro _
      have e1 : 2 ^ (2 ^ (v + 2) + 1) = 2 * 2 ^ 2 ^ (v + 2) := by ring
      have e2 : 2 ^ (2 ^ (v + 2) + 2) = 4 * 2 ^ 2 ^ (v + 2) := by ring
      have := (Row.b (v + 2) (by omega)).numDrops_succ hx (e := 2 ^ (2 ^ (v + 2) + 1) + 4)
        (by omega) (by omega)
      rw [ha] at this
      simpa using this
    | succ w ih =>
      intro hw
      have h0 : 2 ^ 1 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 2 ^ (w + 1 + 1) = 2 ^ (w + 1) + 2 ^ (w + 1) := by ring
      have h2 : 2 ^ (2 ^ (v + 2) + 1) ≤ 2 ^ (2 ^ (v + 2) + 2 ^ (w + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (2 ^ (v + 2) + 2 ^ (w + 1) + 1) ≤ 2 ^ (2 ^ (v + 2) + 2 ^ (w + 1 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h2 h3
      have := (Row.c (v + 2) (w + 1) (by omega) (by omega)).numDrops_succ hx
        (e := 2 ^ (2 ^ (v + 2) + 2 ^ (w + 1)) - 2 ^ 2 ^ (v + 2)) (by omega) (by omega)
      rw [this, ih (by omega), add_assoc]
  -- row (d)
  have h1 : 2 ^ (v + 2) = 2 ^ (v + 1) + 2 ^ (v + 1) := by ring
  have h1' : 2 ^ (v + 2 + 1) = 2 ^ (v + 2) + 2 ^ (v + 2) := by ring
  have h2 : 2 ^ (2 ^ (v + 2) + 1) ≤ 2 ^ (2 ^ (v + 2) + 2 ^ (v + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 ^ (v + 2) + 2 ^ (v + 1) + 1) ≤ 2 ^ (2 ^ (v + 2 + 1) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h2 h3
  have hd := (Row.d (v + 2) (by omega)).numDrops_succ hx
    (e := 2 ^ (2 ^ (v + 2) + 2 ^ (v + 1)) - 2 ^ 2 ^ (v + 2)) (by omega) (by omega)
  -- row (e)
  have he := (Row.e (v + 2) (by omega)).numDrops_succ hx
    (e := 2 ^ (2 ^ (v + 2 + 1) - 1) - 2 ^ 2 ^ (v + 2)) (by omega) (by omega)
  rw [hd, hc v le_rfl] at he
  unfold blockEnd at he ⊢
  omega

/-- The number of drops up to the end of the row (e) with parameter `v` is `(v² + 5v - 2) / 2`. -/
theorem numDrops_blockEnd {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {v : ℕ} (hv : 1 ≤ v) :
    2 * numDrops x (blockEnd v) + 2 = v ^ 2 + 5 * v := by
  induction v, hv using Nat.le_induction with
  | base =>
    have h2 : numDrops x 2 = 0 := by simp [numDrops]
    have h4 := Row.three.numDrops_succ hx (e := 2) (by norm_num) (by norm_num)
    have h9 : numDrops x 9 = numDrops x 4 + 1 :=
      (show Row (4 + 1) 9 _ from Row.e 1 le_rfl).numDrops_succ hx (by norm_num) (by norm_num)
    have : blockEnd 1 = 9 := rfl
    rw [this]; omega
  | succ v hv ih => rw [numDrops_blockEnd_succ hx hv]; nlinarith

/-- Explicit form of Corollary 1.4: `|D(N) - ℓ² / 2| ≤ 6 ℓ` for `N ≥ 9`, where `ℓ = log₂ log₂ N`. -/
theorem abs_numDrops_sub_le {x : ℕ → ℝ × ℝ} (hx : IsSobol x) {N : ℕ} (hN : 9 ≤ N) :
    1 ≤ Real.logb 2 (Real.logb 2 N) ∧
    |(numDrops x N : ℝ) - Real.logb 2 (Real.logb 2 N) ^ 2 / 2| ≤
      6 * Real.logb 2 (Real.logb 2 N) := by
  have hex : ∃ v, N < blockEnd (v + 1) := by
    refine ⟨N, ?_⟩
    have a : N < 2 ^ N := Nat.lt_two_pow_self
    have b : 2 ^ N ≤ 2 ^ (2 ^ (N + 1 + 1) - 1) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have : 2 ^ (N + 1 + 1) = 4 * 2 ^ N := by ring
      omega
    unfold blockEnd; omega
  classical
  obtain ⟨v, hv, hmin⟩ : ∃ v, N < blockEnd (v + 1) ∧ ∀ u < v, ¬ N < blockEnd (u + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun u hu => Nat.find_min hex hu⟩
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · have : blockEnd (0 + 1) = 9 := rfl
      omega
    · exact h
  have hlo : blockEnd v ≤ N := by
    have := hmin (v - 1) (by omega)
    rw [Nat.sub_add_cancel hv1] at this
    omega
  have hVpos : 2 ≤ 2 ^ v := SobolSep.pow_two_le hv1
  -- bounds for the double logarithm
  have hN1 : (2 : ℝ) ^ (2 ^ v : ℕ) ≤ N := by
    have : 2 ^ 2 ^ v ≤ N := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (le_trans (Nat.le_succ _) hlo)
      have : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by ring
      omega
    exact_mod_cast this
  have hN2 : (N : ℝ) ≤ 2 ^ (2 ^ (v + 2) : ℕ) := by
    have h : N ≤ 2 ^ 2 ^ (v + 2) := by
      have a : 2 ^ (2 ^ (v + 2)) = 2 * 2 ^ (2 ^ (v + 2) - 1) := by
        rw [← pow_succ']; congr 1
        have : 0 < 2 ^ (v + 2) := by positivity
        omega
      have b : 1 ≤ 2 ^ (2 ^ (v + 2) - 1) := Nat.one_le_two_pow
      unfold blockEnd at hv
      have c : v + 1 + 1 = v + 2 := rfl
      rw [c] at hv
      omega
    exact_mod_cast h
  have hNpos : (0 : ℝ) < N := by positivity
  have l1 : ((2 : ℝ) ^ v) ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    calc (2 : ℝ) ^ ((2 : ℝ) ^ v) = 2 ^ (2 ^ v : ℕ) := by
          have := Real.rpow_natCast 2 (2 ^ v)
          push_cast at this; exact this
      _ ≤ N := hN1
  have l2 : Real.logb 2 N ≤ (2 : ℝ) ^ (v + 2) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hNpos]
    calc (N : ℝ) ≤ 2 ^ (2 ^ (v + 2) : ℕ) := hN2
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ (v + 2)) := by
          have := Real.rpow_natCast 2 (2 ^ (v + 2))
          push_cast at this; exact this.symm
  have hLpos : 0 < Real.logb 2 N := lt_of_lt_of_le (by positivity) l1
  have m1 : (v : ℝ) ≤ Real.logb 2 (Real.logb 2 N) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hLpos, Real.rpow_natCast]; exact l1
  have m2 : Real.logb 2 (Real.logb 2 N) ≤ (v : ℝ) + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hLpos]
    have : (2 : ℝ) ^ ((v : ℝ) + 2) = 2 ^ (v + 2) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [this]; exact l2
  -- bounds for the number of drops
  have n1 : (v : ℝ) ^ 2 + 5 * v ≤ 2 * numDrops x N + 2 := by
    have := numDrops_blockEnd hx hv1
    have := numDrops_mono x hlo
    exact_mod_cast (by omega : v ^ 2 + 5 * v ≤ 2 * numDrops x N + 2)
  have n2 : 2 * (numDrops x N : ℝ) + 2 ≤ ((v : ℝ) + 1) ^ 2 + 5 * (v + 1) := by
    have := numDrops_blockEnd hx (v := v + 1) (by omega)
    have := numDrops_mono x hv.le
    exact_mod_cast (by omega : 2 * numDrops x N + 2 ≤ (v + 1) ^ 2 + 5 * (v + 1))
  have hv1' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  set l := Real.logb 2 (Real.logb 2 N)
  refine ⟨hv1'.trans m1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Corollary 1.4 of the paper.** `D(N) = (log₂ log₂ N)² / 2 + O(log₂ log₂ N)`. -/
theorem numDrops_isBigO {x : ℕ → ℝ × ℝ} (hx : IsSobol x) :
    (fun N : ℕ => (numDrops x N : ℝ) - 1 / 2 * Real.logb 2 (Real.logb 2 N) ^ 2) =O[atTop]
      fun N : ℕ => Real.logb 2 (Real.logb 2 N) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 9] with N hN
  obtain ⟨h1, h2⟩ := abs_numDrops_sub_le hx hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.logb 2 (Real.logb 2 N))]
  convert h2 using 2
  ring

end SobolMinDistance
