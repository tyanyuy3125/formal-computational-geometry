/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Defs

/-!
# Every finite optimum bounds the planar constant

`(N + 1) * minDisp N ≤ sup`, in the form: stacking an affine copy of an `m`-point set below one of an `n`-point set, with one
separating point, shows `1 / minDisp (m + n + 1) ≤ 1 / minDisp m + 1 / minDisp n`.
-/

open Finset

namespace Dispersion

lemma minDisp_le_disp {P : Finset (ℝ × ℝ)} (h : InSquare P) : minDisp P.card ≤ disp P :=
  csInf_le ⟨0, by rintro A ⟨Q, -, -, rfl⟩; exact disp_nonneg Q⟩ ⟨P, h, rfl, rfl⟩

lemma minDisp_nonneg (N : ℕ) : 0 ≤ minDisp N := by
  obtain ⟨P, h, hc⟩ := exists_config N
  exact le_csInf ⟨_, P, h, hc, rfl⟩ (by rintro A ⟨Q, -, -, rfl⟩; exact disp_nonneg Q)

lemma disp_antitone {P Q : Finset (ℝ × ℝ)} (h : P ⊆ Q) : disp Q ≤ disp P := by
  refine csSup_le ⟨0, 0, 0, 0, 0, ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩, by simp⟩ ?_
  · rintro p - ⟨h1, h2, -⟩; linarith
  · rintro A ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact area_le_disp ⟨h1, h2, h3, h4, h5, h6, fun p hp => h7 p (h hp)⟩

/-- Fewer points: the bound still holds (add arbitrary points of the square). -/
lemma minDisp_le_disp_of_card_le {P : Finset (ℝ × ℝ)} (h : InSquare P) {m : ℕ} (hm : P.card ≤ m) :
    minDisp m ≤ disp P := by
  obtain ⟨S, hS, hSc⟩ := exists_config m
  obtain ⟨Q, hPQ, hQ, hQc⟩ := Finset.exists_subsuperset_card_eq (s := P) (t := P ∪ S) (n := m)
    subset_union_left hm (by rw [← hSc]; exact card_le_card subset_union_right)
  have hin : InSquare Q := fun p hp => (mem_union.1 (hQ hp)).elim (h p) (hS p)
  exact (hQc ▸ minDisp_le_disp hin).trans (disp_antitone hPQ)

/-- The part of `P` with heights strictly between `s` and `s + t`, stretched to the unit square. -/
noncomputable def slab (P : Finset (ℝ × ℝ)) (s t : ℝ) : Finset (ℝ × ℝ) :=
  (P.filter (fun p => s < p.2 ∧ p.2 < s + t)).image (fun p => (p.1, (p.2 - s) / t))

lemma slab_disp {P : Finset (ℝ × ℝ)} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (h1 : s + t ≤ 1) :
    t * disp (slab P s t) ≤ disp P := by
  rw [← le_div_iff₀' ht]
  refine csSup_le ⟨0, 0, 0, 0, 0, ⟨le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩, by simp⟩ ?_
  · rintro p - ⟨h1, h2, -⟩; linarith
  · rintro A ⟨a, b, c, d, ⟨ha, hab, hb, hc, hcd, hd, he⟩, rfl⟩
    have key : EmptyBox P a b (s + t * c) (s + t * d) := by
      refine ⟨ha, hab, hb, by positivity, by nlinarith, by nlinarith, ?_⟩
      rintro p hp ⟨h2, h3, h4, h5⟩
      have hlo : s < p.2 := by nlinarith [mul_nonneg ht.le hc]
      have hhi : p.2 < s + t := by nlinarith
      refine he (p.1, (p.2 - s) / t) (mem_image.2 ⟨p, mem_filter.2 ⟨hp, hlo, hhi⟩, rfl⟩) ⟨h2, h3, ?_, ?_⟩
      · show c < (p.2 - s) / t
        rw [lt_div_iff₀ ht]; linarith
      · show (p.2 - s) / t < d
        rw [div_lt_iff₀ ht]; linarith
    have := area_le_disp key
    rw [le_div_iff₀ ht]; nlinarith

lemma slab_bound {P : Finset (ℝ × ℝ)} (hP : InSquare P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (h1 : s + t ≤ 1)
    {m : ℕ} (hm : (P.filter (fun p => s < p.2 ∧ p.2 < s + t)).card ≤ m) : t * minDisp m ≤ disp P := by
  have hin : InSquare (slab P s t) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hp, h2, h3⟩ := mem_filter.1 hp
    exact ⟨(hP p hp).1, (hP p hp).2.1, div_nonneg (by linarith) ht.le, (div_le_one ht).2 (by linarith)⟩
  exact (mul_le_mul_of_nonneg_left (minDisp_le_disp_of_card_le hin (card_image_le.trans hm)) ht.le).trans
    (slab_disp hs ht h1)

/-- A height that leaves at most `m` points strictly below and at most `n` strictly above. -/
lemma exists_cut (P : Finset (ℝ × ℝ)) (hP : InSquare P) {m n : ℕ} (hc : P.card = m + n + 1) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ (P.filter (fun p => p.2 < y)).card ≤ m ∧ (P.filter (fun p => y < p.2)).card ≤ n := by
  classical
  -- the highest point with at most `m` points strictly below
  have hne : (P.filter (fun q => (P.filter (fun p => p.2 < q.2)).card ≤ m)).Nonempty := by
    have hPn : P.Nonempty := card_pos.1 (by omega)
    obtain ⟨q, hq, hmin⟩ := exists_min_image P (fun p => p.2) hPn
    refine ⟨q, mem_filter.2 ⟨hq, ?_⟩⟩
    rw [filter_eq_empty_iff.2 (fun p hp => not_lt.2 (hmin p hp))]; simp
  obtain ⟨q, hq, hmax⟩ := exists_max_image _ (fun p : ℝ × ℝ => p.2) hne
  obtain ⟨hqP, hqm⟩ := mem_filter.1 hq
  refine ⟨q.2, (hP q hqP).2.2.1, (hP q hqP).2.2.2, hqm, ?_⟩
  by_contra hcon
  push Not at hcon
  have hUn : (P.filter (fun p => q.2 < p.2)).Nonempty := card_pos.1 (by omega)
  obtain ⟨r, hr, hrmin⟩ := exists_min_image _ (fun p : ℝ × ℝ => p.2) hUn
  obtain ⟨hrP, hqr⟩ := mem_filter.1 hr
  have hsub : (P.filter (fun p => p.2 < r.2)).card ≤ m := by
    have hle : P.filter (fun p => p.2 < r.2) ⊆ P \ P.filter (fun p => q.2 < p.2) := by
      intro p hp
      obtain ⟨hpP, hpr⟩ := mem_filter.1 hp
      refine mem_sdiff.2 ⟨hpP, fun h => ?_⟩
      exact absurd (hrmin p h) (not_le.2 hpr)
    have h2 := card_le_card hle
    rw [card_sdiff_of_subset (filter_subset _ _)] at h2
    omega
  exact absurd (hmax r (mem_filter.2 ⟨hrP, hsub⟩)) (not_le.2 hqr)

/-- **Stacking inequality.** -/
theorem minDisp_stack (m n : ℕ) :
    minDisp m * minDisp n ≤ (minDisp m + minDisp n) * minDisp (m + n + 1) := by
  have hm := minDisp_nonneg m
  have hn := minDisp_nonneg n
  rcases (add_nonneg hm hn).eq_or_lt with h0 | hpos
  · have : minDisp m = 0 := by linarith
    simp [this, show minDisp n = 0 by linarith]
  rw [← div_le_iff₀' hpos]
  obtain ⟨P0, h0, hc0⟩ := exists_config (m + n + 1)
  refine le_csInf ⟨_, P0, h0, hc0, rfl⟩ ?_
  rintro A ⟨P, hP, hc, rfl⟩
  obtain ⟨y, hy0, hy1, hlo, hhi⟩ := exists_cut P hP hc
  have hD := disp_nonneg P
  have e1 : y * minDisp m ≤ disp P := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simpa using hD
    · refine slab_bound hP le_rfl h (by linarith) ((card_le_card ?_).trans hlo)
      intro p hp
      obtain ⟨hp, -, h3⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨hp, by linarith⟩
  have e2 : (1 - y) * minDisp n ≤ disp P := by
    rcases hy1.eq_or_lt with h | h
    · rw [h]; simpa using hD
    · refine slab_bound hP hy0 (by linarith) (by linarith) ((card_le_card ?_).trans hhi)
      intro p hp
      obtain ⟨hp, h2, -⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨hp, h2⟩
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right e1 hn, mul_le_mul_of_nonneg_right e2 hm]

/-- Along `N_j = (N + 1) * (j + 1) - 1` the normalised dispersion never falls below `(N + 1) * minDisp N`. -/
theorem minDisp_iterate (N j : ℕ) : minDisp N ≤ (j + 1) * minDisp (N + (N + 1) * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := minDisp_stack N (N + (N + 1) * j)
    rw [show N + (N + (N + 1) * j) + 1 = N + (N + 1) * (j + 1) by ring] at h
    have ha := minDisp_nonneg N
    have hb := minDisp_nonneg (N + (N + 1) * j)
    have hc := minDisp_nonneg (N + (N + 1) * (j + 1))
    push_cast
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hb' : 0 < minDisp (N + (N + 1) * j) := by
      by_contra hcon
      have : minDisp (N + (N + 1) * j) = 0 := le_antisymm (not_lt.1 hcon) hb
      rw [this] at ih; linarith
    -- a b ≤ (a + b) c and a ≤ (j+1) b give a ≤ (j+2) c
    have h3 : (minDisp N + minDisp (N + (N + 1) * j)) * minDisp (N + (N + 1) * (j + 1))
        ≤ ((j + 1) * minDisp (N + (N + 1) * j) + minDisp (N + (N + 1) * j)) * minDisp (N + (N + 1) * (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hc
    have h4 : minDisp (N + (N + 1) * j) * minDisp N
        ≤ minDisp (N + (N + 1) * j) * ((j + 1 + 1) * minDisp (N + (N + 1) * (j + 1))) := by nlinarith
    exact le_of_mul_le_mul_left h4 hb'

/-- **Every finite optimum is a lower bound for the planar constant**: if `n * minDisp n ≤ B` for all large `n`
(that is, `B` is an asymptotic upper bound), then `(N + 1) * minDisp N ≤ B` for EVERY `N`. -/
theorem finite_le_of_eventually {B : ℝ} (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, n * minDisp n ≤ B) (N : ℕ) :
    (N + 1) * minDisp N ≤ B := by
  obtain ⟨n₀, h⟩ := h
  have ha := minDisp_nonneg N
  have key : ∀ j : ℕ, n₀ ≤ j → (N + 1) * minDisp N * (j : ℝ) ≤ B * (j + 1) := by
    intro j hj
    have h1 := h (N + (N + 1) * j) (by nlinarith)
    have h2 := minDisp_iterate N j
    push_cast at h1
    have hc := minDisp_nonneg (N + (N + 1) * j)
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h3 : (N + 1) * j * minDisp (N + (N + 1) * j) ≤ B := by nlinarith [mul_nonneg hN0 hc]
    have h4 : (N + 1) * j * minDisp N ≤ (N + 1) * j * ((j + 1) * minDisp (N + (N + 1) * j)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ := exists_nat_gt (B / ((N + 1) * minDisp N - B))
  have hd : 0 < (N + 1) * minDisp N - B := by linarith
  rw [div_lt_iff₀ hd] at hj
  have h1 := key (max j n₀) (le_max_right _ _)
  have h2 : (j : ℝ) ≤ (max j n₀ : ℕ) := by exact_mod_cast le_max_left _ _
  nlinarith

end Dispersion
