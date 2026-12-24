/-
Copyright (c) 2026 Tianyu Huang. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SobolSep.Basic

/-! # The core problem on `2W` digits, `W = 2^v`

The vectors `u` for which both `u` and `P u` vanish in the first `W-1` places form a space with the
four elements `kel W ε t`, and `P` exchanges `ε` and `t`. The lemmas `core_opp` and `core_same`
solve the inequalities that the high digits of a close pair satisfy. In the paper: Lemma 5.1 is
`K_small`, `pas_kel`, `val_kel`, Lemma 5.2 is `core_opp`, Lemma 5.3 is `core_same`. -/
namespace SobolSep
open Finset

/-- The four vectors `u` of length `2W` such that `u` and `P u` vanish in the first `W-1` places:
the first half is `ε` times the last unit vector, the second half is `t` times the all-ones vector
plus `ε` times the last unit vector. See `K_of`. -/
def kel (W : ℕ) (ε t : ZMod 2) : ℕ → ZMod 2 := fun i =>
  if i < W then ε * e (W-1) i else t + ε * e (W-1) (i-W)

lemma kel_last {W : ℕ} (hW : 0 < W) (ε t) : kel W ε t (W+W-1) = t + ε := by
  simp [kel, e, show ¬ (W+W-1 < W) by omega, show W+W-1-W = W-1 by omega]

lemma kel_hi {W : ℕ} (ε t) (j) : kel W ε t (W+j) = t + ε * e (W-1) j := by
  simp [kel]

/-- `P` swaps the two parameters. -/
lemma pas_kel (v : ℕ) (ε t) : ∀ i < 2^v+2^v,
    pas (2^v+2^v) (kel (2^v) ε t) i = kel (2^v) t ε i := by
  have hhi : ∀ i < 2^v, pas (2^v) (fun j => kel (2^v) ε t (2^v+j)) i
      = t * e (2^v-1) i + ε := by
    intro i hi
    rw [pas_congr (w := fun j => t * (fun _ => (1:ZMod 2)) j + ε * e (2^v-1) j)
      (fun j _ => by rw [kel_hi]; ring), pas_add, pas_smul, pas_smul, pas_one hi, pas_e hi, mul_one]
  intro i hi
  by_cases h : i < 2^v
  · rw [pas_lo _ h, hhi i h, pas_congr (w := fun j => ε * e (2^v-1) j)
      (fun j hj => by simp [kel, hj]), pas_smul, pas_e h]
    simp only [kel, h, ite_true, mul_one]
    linear_combination zaa ε
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [pas_hi _ _ le_rfl, hhi j (by omega), kel_hi]; ring

/-- A vector that vanishes with its image in the first `W-1` places is one of the four. -/
lemma K_of (v : ℕ) {u : ℕ → ZMod 2} (h1 : ∀ i < 2^v-1, u i = 0)
    (h2 : ∀ i < 2^v-1, pas (2^v+2^v) u i = 0) :
    ∃ ε t, ∀ i < 2^v+2^v, u i = kel (2^v) ε t i := by
  have hW : 0 < 2^v := by positivity
  set ε := u (2^v-1) with hε
  set z : ℕ → ZMod 2 := fun j => u (2^v+j) with hz
  set t := z (2^v-1) + ε with ht
  have hlow : ∀ i < 2^v, u i = ε * e (2^v-1) i := by
    intro i hi
    by_cases h : i = 2^v-1
    · rw [h]; simp [e, hε]
    · rw [h1 i (by omega)]; simp [e, h]
  have hzero : ∀ i < 2^v,
      pas (2^v) (fun j => z j + (t * (fun _ => (1:ZMod 2)) j + ε * e (2^v-1) j)) i = 0 := by
    intro i hi
    rw [pas_add, pas_add, pas_smul, pas_smul, pas_one hi, pas_e hi]
    by_cases h : i = 2^v-1
    · have h3 : pas (2^v) z (2^v-1) = z (2^v-1) := by
        have := pas_last (2^v-1) z
        rwa [show 2^v-1+1 = 2^v by omega] at this
      rw [h, h3]; simp only [e, ite_true, ht]
      linear_combination zaa (z (2^v-1)) + zaa ε
    · have h3 := h2 i (by omega)
      rw [pas_lo _ hi, pas_congr hlow, pas_smul, pas_e hi] at h3
      simp only [e, h, ite_false]
      linear_combination h3
  have hz0 : ∀ i < 2^v, z i + (t + ε * e (2^v-1) i) = 0 := by
    intro i hi
    have := pas_pas (fun j => z j + (t * (fun _ => (1:ZMod 2)) j + ε * e (2^v-1) j)) hi
    rw [pas_congr (w := fun _ => 0) hzero] at this
    simp only [pas, mul_zero, sum_const_zero, mul_one] at this
    exact this.symm
  refine ⟨ε, t, fun i hi => ?_⟩
  by_cases h : i < 2^v
  · rw [hlow i h]; simp [kel, h]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [kel_hi]
    have h3 := hz0 j (by omega)
    simp only [hz] at h3
    linear_combination h3 - zaa (t + ε * e (2^v-1) j)

lemma val_kel {W : ℕ} (hW : 0 < W) (ε t : ZMod 2) :
    val (W+W) (kel W ε t) + 2 * (ε.val * t.val) + t.val = ε.val * (2^W+1) + t.val * 2^W := by
  have e1 : val W (e (W-1)) = 1 := by
    have := val_e (W-1); rwa [show W-1+1 = W by omega] at this
  have e2 : val W (fun j => e (W-1) j) = 1 := e1
  have h0 : val W (fun j => kel W ε t j) = ε.val := by
    rw [val_congr (w := fun j => ε * e (W-1) j) (fun j hj => by simp [kel, hj])]
    rcases z2 ε with h | h <;> subst h
    · simp [val_zero]
    · simp only [one_mul]; exact e1
  have h1 := val_one W
  have h2 := val_compl W (e (W-1))
  rw [val_add, show val W (kel W ε t) = ε.val from h0,
    val_congr (m := W) (w := fun j => t + ε * e (W-1) j) (fun j _ => kel_hi ε t j)]
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v0 : (0 : ZMod 2).val = 0 := rfl
  rcases z2 ε with h | h <;> rcases z2 t with h' | h' <;> subst h <;> subst h' <;>
    simp only [zero_mul, one_mul, zero_add, add_zero, v0, v1, val_zero, mul_zero, mul_one] <;> omega

/-- small and with small image: element of `K` -/
lemma K_small (v : ℕ) {u : ℕ → ZMod 2} (h1 : val (2^v+2^v) u < 2 * 2^(2^v))
    (h2 : val (2^v+2^v) (pas (2^v+2^v) u) < 2 * 2^(2^v)) :
    ∃ ε t, ∀ i < 2^v+2^v, u i = kel (2^v) ε t i := by
  have hW : 0 < 2^v := by positivity
  have hs : 2^v+2^v = (2^v-1) + (2^v+1) := by omega
  have hp : 2 * 2^(2^v) = 2^(2^v+1) := by rw [pow_succ]; ring
  rw [hp] at h1 h2
  apply K_of
  · rw [hs] at h1; exact val_small h1
  · have : ∀ x : ℕ → ZMod 2, val (2^v+2^v) x < 2^(2^v+1) → ∀ i < 2^v-1, x i = 0 := by
      intro x hx; rw [hs] at hx; exact val_small hx
    exact this _ h2

lemma pas_oneL (v) : ∀ i < 2^v+2^v, pas (2^v+2^v) (fun _ => 1) i = e (2^v+2^v-1) i := by
  intro i hi
  have h : 2^v+2^v = 2^(v+1) := by ring
  rw [h] at hi ⊢; exact pas_one hi
lemma pas_eL (v) : ∀ i < 2^v+2^v, pas (2^v+2^v) (e (2^v+2^v-1)) i = 1 := by
  intro i hi
  have h : 2^v+2^v = 2^(v+1) := by ring
  rw [h] at hi ⊢; exact pas_e hi

lemma val_flip' {L : ℕ} (hL : 0 < L) (u) :
    val L (fun i => u i + e (L-1) i) + 2 * (u (L-1)).val = val L u + 1 := by
  have := val_flip (L-1) u; rwa [show L-1+1 = L by omega] at this

set_option linter.unusedTactic false in
/-- Neighbours on opposite sides in the two coordinates: one solution, up to two patterns of the
xor that `shape` excludes later. -/
lemma core_opp {v : ℕ} (hv : 1 ≤ v) {a b : ℕ → ZMod 2}
    (hx : val (2^v+2^v) b + 2^(2^v+2^v) < val (2^v+2^v) a + 2 * 2^(2^v))
    (hy : val (2^v+2^v) (pas (2^v+2^v) a) + 2^(2^v+2^v)
        < val (2^v+2^v) (pas (2^v+2^v) b) + 2 * 2^(2^v)) :
    (∀ i < 2^v+2^v, a i = 1 ∧ b i = e (2^v+2^v-1) i) ∨
    (∀ i < 2^v+2^v, a i + b i = 1 + e (2^v+2^v-1) i + kel (2^v) 1 0 i) ∨
    (∀ i < 2^v+2^v, a i + b i = 1 + e (2^v+2^v-1) i + kel (2^v) 0 1 i) := by
  have hW : 2 ≤ 2^v := by calc 2 = 2^1 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hM : 4 ≤ 2^(2^v) := by calc 4 = 2^2 := rfl
                              _ ≤ 2^(2^v) := Nat.pow_le_pow_right (by norm_num) hW
  have hp := pas_oneL v
  have hq := pas_eL v
  have hk := pas_kel v
  have hks := @K_small v
  have hkl := @kel_last (2^v) (by omega)
  have hkv := @val_kel (2^v) (by omega)
  have hL0 : 0 < 2^v+2^v := by omega
  generalize 2^v+2^v = L at *
  generalize 2^(2^v) = M at *
  have ra := val_compl L a
  have rb := val_flip' hL0 b
  have ya := val_flip' hL0 (pas L a)
  have yb := val_compl L (pas L b)
  have pr : ∀ i < L, pas L (fun i => 1 + a i) i = pas L a i + e (L-1) i := fun i hi => by
    rw [pas_add L (fun _ => 1), hp i hi, add_comm]
  have ps : ∀ i < L, pas L (fun i => b i + e (L-1) i) i = 1 + pas L b i := fun i hi => by
    rw [pas_add, hq i hi, add_comm]
  have la := val_lt L a
  have lb := val_lt L (pas L b)
  obtain ⟨ε, t, h1⟩ := hks (u := fun i => 1 + a i) (by omega) (by rw [val_congr pr]; omega)
  obtain ⟨ε', t', h2⟩ := hks (u := fun i => b i + e (L-1) i) (by omega)
    (by rw [val_congr ps]; omega)
  have h3 : ∀ i < L, pas L a i + e (L-1) i = kel (2^v) t ε i := fun i hi => by
    rw [← pr i hi, pas_congr h1, hk _ _ i hi]
  have h4 : ∀ i < L, 1 + pas L b i = kel (2^v) t' ε' i := fun i hi => by
    rw [← ps i hi, pas_congr h2, hk _ _ i hi]
  rw [val_congr h1] at ra
  rw [val_congr h2] at rb
  rw [val_congr h3] at ya
  rw [val_congr h4] at yb
  have b1 : b (L-1) = t' + ε' + 1 := by
    have := h2 (L-1) (by omega)
    rw [hkl] at this; simp only [e, ite_true] at this
    linear_combination this - zaa 1
  have b2 : pas L a (L-1) = ε + t + 1 := by
    have := h3 (L-1) (by omega)
    rw [hkl] at this; simp only [e, ite_true] at this
    linear_combination this - zaa 1
  rw [b1] at rb; rw [b2] at ya
  have k1 := hkv ε t
  have k2 := hkv t ε
  have k3 := hkv ε' t'
  have k4 := hkv t' ε'
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have a2 : (1 + 1 : ZMod 2) = 0 := rfl
  have fin : ∀ i < L, a i + b i = 1 + e (L-1) i + (kel (2^v) ε t i + kel (2^v) ε' t' i) := by
    intro i hi
    linear_combination h1 i hi + h2 i hi - zaa 1 - zaa (e (L-1) i)
  rcases z2 ε with rfl | rfl <;> rcases z2 t with rfl | rfl <;>
    rcases z2 ε' with rfl | rfl <;> rcases z2 t' with rfl | rfl <;>
    simp only [zero_mul, one_mul, zero_add, add_zero, v0, v1, a2, mul_zero, mul_one]
      at ra rb ya yb k1 k2 k3 k4 <;>
    first
    | (exfalso; omega)
    | (left; intro i hi
       have h5 := h1 i hi; have h6 := h2 i hi
       have h7 : kel (2^v) 0 0 i = 0 := by simp [kel]
       rw [h7] at h5 h6
       exact ⟨by linear_combination h5 - zaa 1, by linear_combination h6 - zaa (e (L-1) i)⟩)
    | (right; left; intro i hi; rw [fin i hi]; congr 1; simp [kel]; done)
    | (right; right; intro i hi; rw [fin i hi]; congr 1; simp [kel]; done)

/-- Neighbours on the same side in both coordinates, both last digits 0: one solution. -/
lemma core_same {v : ℕ} (hv : 1 ≤ v) {a b : ℕ → ZMod 2}
    (ha : a (2^v+2^v-1) = 0) (hb : b (2^v+2^v-1) = 0)
    (hx : val (2^v+2^v) b + 2^(2^v+2^v) < val (2^v+2^v) a + 2 * 2^(2^v))
    (hy : val (2^v+2^v) (pas (2^v+2^v) b) + 2^(2^v+2^v)
        < val (2^v+2^v) (pas (2^v+2^v) a) + 2 * 2^(2^v)) :
    ∀ i < 2^v+2^v, a i = 1 + e (2^v+2^v-1) i ∧ b i = 0 := by
  have hW : 2 ≤ 2^v := by calc 2 = 2^1 := rfl
                          _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hM : 4 ≤ 2^(2^v) := by calc 4 = 2^2 := rfl
                              _ ≤ 2^(2^v) := Nat.pow_le_pow_right (by norm_num) hW
  have hp := pas_oneL v
  have hq := pas_eL v
  have hks := @K_small v
  have hkl := @kel_last (2^v) (by omega)
  have hkv := @val_kel (2^v) (by omega)
  have hL0 : 0 < 2^v+2^v := by omega
  generalize 2^v+2^v = L at *
  generalize 2^(2^v) = M at *
  have ra := val_compl L a
  have rr := val_flip' hL0 (fun i => 1 + a i)
  have ya := val_compl L (pas L a)
  have yr := val_flip' hL0 (fun i => 1 + pas L a i)
  have pr : ∀ i < L, pas L (fun i => 1 + a i + e (L-1) i) i = 1 + pas L a i + e (L-1) i :=
    fun i hi => by rw [pas_add, pas_add L (fun _ => 1), hp i hi, hq i hi]; ring
  have la := val_lt L a
  have lb := val_lt L (pas L a)
  obtain ⟨ε, t, h1⟩ := hks (u := fun i => 1 + a i + e (L-1) i) (by omega)
    (by rw [val_congr pr]; omega)
  obtain ⟨ε', t', h2⟩ := hks (u := b) (by omega) (by omega)
  rw [val_congr h1] at rr
  simp only [ha, add_zero] at rr
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have b1 : t + ε = 0 := by
    have := h1 (L-1) (by omega)
    rw [hkl, ha] at this; simp only [e, ite_true] at this
    rw [← this]; rfl
  have b2 : t' + ε' = 0 := by rw [← hkl, ← h2 _ (by omega), hb]
  rw [val_congr h2] at hx
  have k1 := hkv ε t
  have k3 := hkv ε' t'
  rcases z2 ε with rfl | rfl <;> rcases z2 t with rfl | rfl <;>
    rcases z2 ε' with rfl | rfl <;> rcases z2 t' with rfl | rfl <;>
    simp only [zero_mul, one_mul, zero_add, add_zero, v0, v1, mul_zero, mul_one]
      at ra rr k1 k3 b1 b2 <;>
    first
    | (exfalso; exact absurd b1 (by decide))
    | (exfalso; exact absurd b2 (by decide))
    | (exfalso; omega)
    | (intro i hi
       have h5 := h1 i hi; have h6 := h2 i hi
       have h7 : kel (2^v) 0 0 i = 0 := by simp [kel]
       rw [h7] at h5 h6
       exact ⟨by linear_combination h5 - zaa 1 - zaa (e (L-1) i), h6⟩)

/-- `P` exchanges the two exceptional patterns of `core_opp`. -/
lemma pas_alt {v : ℕ} {δ : ℕ → ZMod 2} {ε t}
    (h : ∀ i < 2^v+2^v, δ i = 1 + e (2^v+2^v-1) i + kel (2^v) ε t i) :
    ∀ i < 2^v+2^v, pas (2^v+2^v) δ i = 1 + e (2^v+2^v-1) i + kel (2^v) t ε i := by
  intro i hi
  rw [pas_congr (w := fun j => ((fun _ => (1:ZMod 2)) j + e (2^v+2^v-1) j) + kel (2^v) ε t j) h,
    pas_add, pas_add, pas_oneL v i hi, pas_eL v i hi, pas_kel v _ _ i hi]
  ring

end SobolSep
