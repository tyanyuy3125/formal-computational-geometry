/-
Copyright (c) 2026 Tianyu Huang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dispersion.Defs

/-! Sliding strips over a finite point set: pairs of neighbours, their life intervals and three counts. -/

open Finset

namespace Dispersion

/-- Data of a pair `e = (l,r)` of `Q` with an empty span: `b` / `t` = height of the nearest point below / above the pair with
abscissa between (or the walls `c`, `1`). -/
def PairData27 (Q : Finset (ℝ × ℝ)) (c : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)) (b t : ℝ) : Prop :=
  c ≤ b ∧ b < min e.1.2 e.2.2 ∧ max e.1.2 e.2.2 < t ∧ t ≤ 1 ∧
  (b = c ∨ ∃ z ∈ Q, e.1.1 < z.1 ∧ z.1 < e.2.1 ∧ z.2 = b) ∧
  (∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → z.2 ≤ b ∨ t ≤ z.2) ∧
  (∀ x : ℝ, c ≤ x → x < min e.1.2 e.2.2 → (∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → z.2 < min e.1.2 e.2.2 → z.2 ≤ x) → b ≤ x) ∧
  (∀ x : ℝ, x < 1 → max e.1.2 e.2.2 ≤ x → (∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → max e.1.2 e.2.2 < z.2 → x < z.2) → x < t)

/-- The pairs with an empty span. -/
noncomputable def pairs27 (Q : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := by
  classical
  exact (Q ×ˢ Q).filter (fun e => e.1.1 < e.2.1 ∧
    ∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → z.2 < min e.1.2 e.2.2 ∨ max e.1.2 e.2.2 < z.2)

lemma mem_pairs27 {Q : Finset (ℝ × ℝ)} {e : (ℝ × ℝ) × (ℝ × ℝ)} : e ∈ pairs27 Q ↔ (e.1 ∈ Q ∧ e.2 ∈ Q) ∧ e.1.1 < e.2.1 ∧
    ∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → z.2 < min e.1.2 e.2.2 ∨ max e.1.2 e.2.2 < z.2 := by
  classical
  unfold pairs27
  rw [Finset.mem_filter, Finset.mem_product]

lemma exists_data27 {Q : Finset (ℝ × ℝ)} {c : ℝ} (hQ : ∀ z ∈ Q, c < z.2 ∧ z.2 < 1) :
    ∀ e ∈ pairs27 Q, ∃ bt : ℝ × ℝ, PairData27 Q c e bt.1 bt.2 := by
  classical
  intro e he
  obtain ⟨⟨h1, h2⟩, hlt, hsp⟩ := mem_pairs27.1 he
  let B := insert c ((Q.filter (fun z => (e.1.1 < z.1 ∧ z.1 < e.2.1) ∧ z.2 < min e.1.2 e.2.2)).image Prod.snd)
  let T := insert (1 : ℝ) ((Q.filter (fun z => (e.1.1 < z.1 ∧ z.1 < e.2.1) ∧ max e.1.2 e.2.2 < z.2)).image Prod.snd)
  have hB : B.Nonempty := insert_nonempty _ _
  have hT : T.Nonempty := insert_nonempty _ _
  have mB := B.max'_mem hB
  have mT := T.min'_mem hT
  have sB : ∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → z.2 < min e.1.2 e.2.2 → z.2 ≤ B.max' hB := fun z hz g1 g2 g3 =>
    B.le_max' _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨hz, ⟨g1, g2⟩, g3⟩)))
  have sT : ∀ z ∈ Q, e.1.1 < z.1 → z.1 < e.2.1 → max e.1.2 e.2.2 < z.2 → T.min' hT ≤ z.2 := fun z hz g1 g2 g3 =>
    T.min'_le _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨hz, ⟨g1, g2⟩, g3⟩)))
  refine ⟨(B.max' hB, T.min' hT), B.le_max' _ (mem_insert_self _ _), ?_, ?_, T.min'_le _ (mem_insert_self _ _), ?_, ?_, ?_, ?_⟩
  · rcases mem_insert.1 mB with h | h
    · rw [h]; exact lt_min (hQ _ h1).1 (hQ _ h2).1
    · obtain ⟨z, hz, h⟩ := mem_image.1 h
      rw [← h]; exact (mem_filter.1 hz).2.2
  · rcases mem_insert.1 mT with h | h
    · rw [h]; exact max_lt (hQ _ h1).2 (hQ _ h2).2
    · obtain ⟨z, hz, h⟩ := mem_image.1 h
      rw [← h]; exact (mem_filter.1 hz).2.2
  · rcases mem_insert.1 mB with h | h
    · exact Or.inl h
    · obtain ⟨z, hz, h⟩ := mem_image.1 h
      have := mem_filter.1 hz
      exact Or.inr ⟨z, this.1, this.2.1.1, this.2.1.2, h⟩
  · intro z hz g1 g2
    exact (hsp z hz g1 g2).imp (sB z hz g1 g2) (sT z hz g1 g2)
  · intro x hx _ h
    rcases mem_insert.1 mB with h' | h'
    · simpa only [h'] using hx
    · obtain ⟨z, hz, h'⟩ := mem_image.1 h'
      have := mem_filter.1 hz
      simpa only [← h'] using h z this.1 this.2.1.1 this.2.1.2 this.2.2
  · intro x hx _ h
    rcases mem_insert.1 mT with h' | h'
    · simpa only [h'] using hx
    · obtain ⟨z, hz, h'⟩ := mem_image.1 h'
      have := mem_filter.1 hz
      simpa only [← h'] using h z this.1 this.2.1.1 this.2.1.2 this.2.2

section
variable {Q : Finset (ℝ × ℝ)} {c : ℝ} {b t : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

/-- Two pairs with the same left point: a strip `(y, y+s]` seen by both forces the same right point. -/
lemma left_inj27 (hx : ∀ z ∈ Q, ∀ w ∈ Q, z.1 = w.1 → z = w) (hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e))
    {e e' : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ pairs27 Q) (he' : e' ∈ pairs27 Q) (hl : e.1 = e'.1)
    (h1 : b e' < e.2.2) (h2 : e.2.2 < t e') (h3 : b e < e'.2.2) (h4 : e'.2.2 < t e) : e = e' := by
  obtain ⟨⟨m1, m2⟩, l1, -⟩ := mem_pairs27.1 he
  obtain ⟨⟨m1', m2'⟩, l1', -⟩ := mem_pairs27.1 he'
  have d := (hd e he).2.2.2.2.2.1
  have d' := (hd e' he').2.2.2.2.2.1
  refine Prod.ext hl (hx _ m2 _ m2' ?_)
  rcases lt_trichotomy e.2.1 e'.2.1 with h | h | h
  · rcases d' e.2 m2 (hl ▸ l1) h with g | g <;> linarith
  · exact h
  · rcases d e'.2 m2' (hl ▸ l1') h with g | g <;> linarith

lemma right_inj27 (hx : ∀ z ∈ Q, ∀ w ∈ Q, z.1 = w.1 → z = w) (hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e))
    {e e' : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ pairs27 Q) (he' : e' ∈ pairs27 Q) (hl : e.2 = e'.2)
    (h1 : b e' < e.1.2) (h2 : e.1.2 < t e') (h3 : b e < e'.1.2) (h4 : e'.1.2 < t e) : e = e' := by
  obtain ⟨⟨m1, m2⟩, l1, -⟩ := mem_pairs27.1 he
  obtain ⟨⟨m1', m2'⟩, l1', -⟩ := mem_pairs27.1 he'
  have d := (hd e he).2.2.2.2.2.1
  have d' := (hd e' he').2.2.2.2.2.1
  refine Prod.ext (hx _ m1 _ m1' ?_) hl
  rcases lt_trichotomy e.1.1 e'.1.1 with h | h | h
  · rcases d e'.1 m1' h (hl ▸ l1') with g | g <;> linarith
  · exact h
  · rcases d' e.1 m1 h (hl ▸ l1) with g | g <;> linarith

/-- **Count 1.** At every strip `(y, y+s]` there are at most as many pairs of neighbours as points. -/
lemma count_alive27 (hx : ∀ z ∈ Q, ∀ w ∈ Q, z.1 = w.1 → z = w) (hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e)) (y s : ℝ) :
    ((pairs27 Q).filter (fun e => max (b e) (max e.1.2 e.2.2 - s) ≤ y ∧ y < min (min e.1.2 e.2.2) (t e - s))).card
      ≤ (Q.filter (fun z => z.2 - s ≤ y ∧ y < z.2)).card := by
  refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
  · intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    refine mem_coe.2 (mem_filter.2 ⟨(mem_pairs27.1 he).1.1, ?_, ?_⟩)
    · linarith [le_max_right (b e) (max e.1.2 e.2.2 - s), le_max_left e.1.2 e.2.2]
    · linarith [min_le_left (min e.1.2 e.2.2) (t e - s), min_le_left e.1.2 e.2.2]
  · intro e he e' he' hl
    obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨he', h1', h2'⟩ := mem_filter.1 (mem_coe.1 he')
    have a1 := le_max_left (b e) (max e.1.2 e.2.2 - s)
    have a2 := le_max_right (b e) (max e.1.2 e.2.2 - s)
    have a3 := le_max_right e.1.2 e.2.2
    have a4 := min_le_left (min e.1.2 e.2.2) (t e - s)
    have a5 := min_le_right (min e.1.2 e.2.2) (t e - s)
    have a6 := min_le_right e.1.2 e.2.2
    have a1' := le_max_left (b e') (max e'.1.2 e'.2.2 - s)
    have a2' := le_max_right (b e') (max e'.1.2 e'.2.2 - s)
    have a3' := le_max_right e'.1.2 e'.2.2
    have a4' := min_le_left (min e'.1.2 e'.2.2) (t e' - s)
    have a5' := min_le_right (min e'.1.2 e'.2.2) (t e' - s)
    have a6' := min_le_right e'.1.2 e'.2.2
    exact left_inj27 hx hd he he' hl (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Count 2.** For every strip height `s`, at most `3` pairs per point (plus the pairs of the lowest strip) are ever neighbours:
a pair is born when its upper point enters at the top (two pairs per point) or when a point leaves at the bottom (one pair). -/
lemma count_born27 (hx : ∀ z ∈ Q, ∀ w ∈ Q, z.1 = w.1 → z = w) (hy : ∀ z ∈ Q, ∀ w ∈ Q, z.2 = w.2 → z = w)
    (hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e)) (hQ : ∀ z ∈ Q, c < z.2) (s : ℝ) :
    ((pairs27 Q).filter (fun e => max e.1.2 e.2.2 - min e.1.2 e.2.2 < s ∧ s < t e - b e)).card
      ≤ 3 * Q.card + (Q.filter (fun z => z.2 ≤ c + s)).card := by
  classical
  set E := (pairs27 Q).filter (fun e => max e.1.2 e.2.2 - min e.1.2 e.2.2 < s ∧ s < t e - b e) with hE
  let E1 := E.filter (fun e => b e ≤ max e.1.2 e.2.2 - s ∧ e.2.2 ≤ e.1.2)
  let E2 := E.filter (fun e => b e ≤ max e.1.2 e.2.2 - s ∧ e.1.2 < e.2.2)
  let E3 := E.filter (fun e => max e.1.2 e.2.2 - s < b e ∧ b e ≠ c)
  let E4 := E.filter (fun e => max e.1.2 e.2.2 - s < b e ∧ b e = c)
  have cov : E ⊆ (E1 ∪ E2) ∪ (E3 ∪ E4) := by
    intro e he
    simp only [E1, E2, E3, E4, mem_union, mem_filter, he, true_and]
    rcases le_or_gt (b e) (max e.1.2 e.2.2 - s) with h | h
    · rcases le_or_gt e.2.2 e.1.2 with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr ⟨h, h'⟩)
    · by_cases h' : b e = c
      · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h, h'⟩)
  have c1 : E1.card ≤ Q.card := by
    refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
    · intro e he
      exact mem_coe.2 (mem_pairs27.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 he)).1).1).1.1
    · intro e he e' he' hl
      obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨he, h3, h4⟩ := mem_filter.1 he
      obtain ⟨he', h1', h2'⟩ := mem_filter.1 (mem_coe.1 he')
      obtain ⟨he', h3', h4'⟩ := mem_filter.1 he'
      have dd := (hd e he).2.2.1
      have dd' := (hd e' he').2.2.1
      have hl2 : e.1.2 = e'.1.2 := by rw [show e.1 = e'.1 from hl]
      rw [max_eq_left h2] at h1 h3 dd
      rw [min_eq_right h2] at h3
      rw [max_eq_left h2'] at h1' h3' dd'
      rw [min_eq_right h2'] at h3'
      exact left_inj27 hx hd he he' hl (by linarith) (by linarith) (by linarith) (by linarith)
  have c2 : E2.card ≤ Q.card := by
    refine card_le_card_of_injOn (fun e => e.2) ?_ ?_
    · intro e he
      exact mem_coe.2 (mem_pairs27.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 he)).1).1).1.2
    · intro e he e' he' hl
      obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨he, h3, h4⟩ := mem_filter.1 he
      obtain ⟨he', h1', h2'⟩ := mem_filter.1 (mem_coe.1 he')
      obtain ⟨he', h3', h4'⟩ := mem_filter.1 he'
      have dd := (hd e he).2.2.1
      have dd' := (hd e' he').2.2.1
      have hl2 : e.2.2 = e'.2.2 := by rw [show e.2 = e'.2 from hl]
      rw [max_eq_right h2.le] at h1 h3 dd
      rw [min_eq_left h2.le] at h3
      rw [max_eq_right h2'.le] at h1' h3' dd'
      rw [min_eq_left h2'.le] at h3'
      exact right_inj27 hx hd he he' hl (by linarith) (by linarith) (by linarith) (by linarith)
  have hz : ∀ e ∈ E3, ∃ z ∈ Q, e.1.1 < z.1 ∧ z.1 < e.2.1 ∧ z.2 = b e := by
    intro e he
    obtain ⟨he, -, h2⟩ := mem_filter.1 he
    exact ((hd e (mem_filter.1 he).1).2.2.2.2.1).resolve_left h2
  choose! ζ z1 z2 z3 z4 using hz
  have c3 : E3.card ≤ Q.card := by
    refine card_le_card_of_injOn ζ (fun e he => mem_coe.2 (z1 e (mem_coe.1 he))) ?_
    intro e he e' he' hl
    have p1 := z2 e (mem_coe.1 he)
    have p2 := z3 e (mem_coe.1 he)
    have p3 := z4 e (mem_coe.1 he)
    have p1' := z2 e' (mem_coe.1 he')
    have p2' := z3 e' (mem_coe.1 he')
    have p3' := z4 e' (mem_coe.1 he')
    obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨he, h3, h4⟩ := mem_filter.1 he
    obtain ⟨he', h1', h2'⟩ := mem_filter.1 (mem_coe.1 he')
    obtain ⟨he', h3', h4'⟩ := mem_filter.1 he'
    rw [← hl] at p1' p2' p3'
    have hb : b e = b e' := by rw [← p3, ← p3']
    have d := hd e he
    have d' := hd e' he'
    obtain ⟨⟨m1, m2⟩, -, -⟩ := mem_pairs27.1 he
    obtain ⟨⟨m1', m2'⟩, -, -⟩ := mem_pairs27.1 he'
    have a1 := le_max_left e.1.2 e.2.2
    have a2 := le_max_right e.1.2 e.2.2
    have a3 := min_le_left e.1.2 e.2.2
    have a4 := min_le_right e.1.2 e.2.2
    have a1' := le_max_left e'.1.2 e'.2.2
    have a2' := le_max_right e'.1.2 e'.2.2
    have a3' := min_le_left e'.1.2 e'.2.2
    have a4' := min_le_right e'.1.2 e'.2.2
    have q := d.2.1
    have q' := d'.2.1
    have g := d.2.2.2.2.2.1
    have g' := d'.2.2.2.2.2.1
    refine Prod.ext (hx _ m1 _ m1' ?_) (hx _ m2 _ m2' ?_)
    · rcases lt_trichotomy e.1.1 e'.1.1 with h | h | h
      · rcases g e'.1 m1' h (p1'.trans p2) with k | k <;> linarith
      · exact h
      · rcases g' e.1 m1 h (p1.trans p2') with k | k <;> linarith
    · rcases lt_trichotomy e.2.1 e'.2.1 with h | h | h
      · rcases g' e.2 m2 (p1'.trans p2) h with k | k <;> linarith
      · exact h
      · rcases g e'.2 m2' (p1.trans p2') h with k | k <;> linarith
  have c4 : E4.card ≤ (Q.filter (fun z => z.2 ≤ c + s)).card := by
    refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
    · intro e he
      obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      refine mem_coe.2 (mem_filter.2 ⟨(mem_pairs27.1 (mem_filter.1 he).1).1.1, ?_⟩)
      have := le_max_left e.1.2 e.2.2
      show e.1.2 ≤ c + s
      linarith
    · intro e he e' he' hl
      obtain ⟨he, h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨he, h3, h4⟩ := mem_filter.1 he
      obtain ⟨he', h1', h2'⟩ := mem_filter.1 (mem_coe.1 he')
      obtain ⟨he', h3', h4'⟩ := mem_filter.1 he'
      have a2 := le_max_right e.1.2 e.2.2
      have a2' := le_max_right e'.1.2 e'.2.2
      have q := hQ _ (mem_pairs27.1 he).1.2
      have q' := hQ _ (mem_pairs27.1 he').1.2
      exact left_inj27 hx hd he he' hl (by linarith) (by linarith) (by linarith) (by linarith)
  have := card_le_card cov
  have u1 := card_union_le (E1 ∪ E2) (E3 ∪ E4)
  have u2 := card_union_le E1 E2
  have u3 := card_union_le E3 E4
  omega

/-- **Cover.** The gaps of the neighbours in the strip `(y, y+s]` fill the width up to two empty boxes at the ends. -/
lemma cover27 (hd : ∀ e ∈ pairs27 Q, PairData27 Q c e (b e) (t e)) (hQ : ∀ z ∈ Q, 0 < z.1 ∧ z.1 < 1)
    {a s y : ℝ} (hs : 0 < s) (hcy : c ≤ y) (hys : y + s < 1)
    (hbox : ∀ x0 x1 : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 1 → (∀ z ∈ Q, ¬ (x0 < z.1 ∧ z.1 < x1 ∧ y < z.2 ∧ z.2 < y + s)) → (x1 - x0) * s ≤ a) :
    1 - 2 * (a / s) ≤ ∑ e ∈ (pairs27 Q).filter (fun e => max (b e) (max e.1.2 e.2.2 - s) ≤ y ∧ y < min (min e.1.2 e.2.2) (t e - s)),
      (e.2.1 - e.1.1) := by
  classical
  set F := (pairs27 Q).filter (fun e => max (b e) (max e.1.2 e.2.2 - s) ≤ y ∧ y < min (min e.1.2 e.2.2) (t e - s)) with hF
  let Z := Q.filter (fun z => y < z.2 ∧ z.2 ≤ y + s)
  have hF0 : 0 ≤ ∑ e ∈ F, (e.2.1 - e.1.1) := sum_nonneg (fun e he => by
    linarith [(mem_pairs27.1 (mem_filter.1 he).1).2.1])
  have ha : 0 ≤ a / s := by
    have := hbox 0 0 le_rfl le_rfl zero_le_one (fun z _ h => by linarith [h.1, h.2.1])
    exact div_nonneg (by simpa using this) hs.le
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · have := hbox 0 1 le_rfl zero_le_one le_rfl (fun z hz h => by
      have : z ∈ Z := mem_filter.2 ⟨hz, h.2.2.1, h.2.2.2.le⟩
      rw [hZ] at this; simp at this)
    have h1 : 1 ≤ a / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  · obtain ⟨p, hp, pmin⟩ := exists_min_image Z Prod.fst hZ
    obtain ⟨q, hq, qmax⟩ := exists_max_image Z Prod.fst hZ
    have hpQ := (mem_filter.1 hp).1
    have hqQ := (mem_filter.1 hq).1
    have g1 : p.1 ≤ a / s := by
      rw [le_div_iff₀ hs]
      have := hbox 0 p.1 le_rfl (hQ p hpQ).1.le (hQ p hpQ).2.le (fun z hz h => by
        have := pmin z (mem_filter.2 ⟨hz, h.2.2.1, h.2.2.2.le⟩); linarith [h.2.1])
      linarith
    have g2 : 1 - q.1 ≤ a / s := by
      rw [le_div_iff₀ hs]
      exact hbox q.1 1 (hQ q hqQ).1.le (hQ q hqQ).2.le le_rfl (fun z hz h => by
        have := qmax z (mem_filter.2 ⟨hz, h.2.2.1, h.2.2.2.le⟩); linarith [h.1])
    have sub : Set.Ico p.1 q.1 ⊆ ⋃ e ∈ F, Set.Ico e.1.1 e.2.1 := by
      intro x hx
      obtain ⟨l, hl, lmax⟩ := exists_max_image (Z.filter (fun z => z.1 ≤ x)) Prod.fst ⟨p, mem_filter.2 ⟨hp, hx.1⟩⟩
      obtain ⟨r, hr, rmin⟩ := exists_min_image (Z.filter (fun z => x < z.1)) Prod.fst ⟨q, mem_filter.2 ⟨hq, hx.2⟩⟩
      obtain ⟨hlZ, hlx⟩ := mem_filter.1 hl
      obtain ⟨hrZ, hrx⟩ := mem_filter.1 hr
      obtain ⟨hlQ, l1, l2⟩ := mem_filter.1 hlZ
      obtain ⟨hrQ, r1, r2⟩ := mem_filter.1 hrZ
      have out : ∀ z ∈ Q, l.1 < z.1 → z.1 < r.1 → z.2 ≤ y ∨ y + s < z.2 := by
        intro z hz k1 k2
        by_contra hcon
        push Not at hcon
        have hzZ : z ∈ Z := mem_filter.2 ⟨hz, hcon.1, hcon.2⟩
        rcases le_or_gt z.1 x with k | k
        · linarith [lmax z (mem_filter.2 ⟨hzZ, k⟩)]
        · linarith [rmin z (mem_filter.2 ⟨hzZ, k⟩)]
      have mn : y < min l.2 r.2 := lt_min l1 r1
      have mx : max l.2 r.2 ≤ y + s := max_le l2 r2
      have he : (l, r) ∈ pairs27 Q := mem_pairs27.2 ⟨⟨hlQ, hrQ⟩, hlx.trans_lt hrx, fun z hz k1 k2 =>
        (out z hz k1 k2).imp (fun h => h.trans_lt mn) (fun h => mx.trans_lt h)⟩
      have d := hd _ he
      have k1 : b (l, r) ≤ y := d.2.2.2.2.2.2.1 y hcy mn (fun z hz j1 j2 j3 => by
        rcases out z hz j1 j2 with h | h
        · exact h
        · exact absurd (h.trans (j3.trans_le (min_le_max.trans mx))) (lt_irrefl _))
      have k2 : y + s < t (l, r) := d.2.2.2.2.2.2.2 (y + s) hys mx (fun z hz j1 j2 j3 => by
        rcases out z hz j1 j2 with h | h
        · exact absurd ((mn.trans_le min_le_max).trans (j3.trans_le h)) (lt_irrefl _)
        · exact h)
      refine Set.mem_iUnion₂.2 ⟨(l, r), mem_filter.2 ⟨he, max_le k1 (by simpa using mx), lt_min mn (by linarith)⟩, hlx, hrx⟩
    have hvol := (MeasureTheory.measure_mono sub).trans (MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) F _)
    simp only [Real.volume_Ico] at hvol
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => by linarith [(mem_pairs27.1 (mem_filter.1 he).1).2.1]),
      ENNReal.ofReal_le_ofReal_iff hF0] at hvol
    linarith

end

end Dispersion
