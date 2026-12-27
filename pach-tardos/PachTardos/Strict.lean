module

public import PachTardos.Projection

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E T : Finset α} {k : ℕ} {w : α → ℝ}
  {C L : Finset (Finset α)} {A B : ℝ}

/-- Bound the normalized deletion mass of each label, using strictness
at the self-comparison whenever the outer weight exceeds one. -/
lemma down_strict (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (hab : A ≤ B) (hb1 : 1 < B) (he : E ∈ I.powersetCard (k+1)) {x} (hx : x ∈ E) :
    down w I k E x * E.card < B := by
  have h : ∑ _y ∈ E, down w I k E x < ∑ y ∈ E, B * down w I k E y := by
    apply sum_lt_sum
    · intro y hy
      exact (down_le hw hb he hx hy).trans
        (mul_le_mul_of_nonneg_right hab (down_pos hw he hy).le)
    · exact ⟨x,hx,lt_mul_of_one_lt_left (down_pos hw he hx) hb1⟩
  rwa [sum_const, nsmul_eq_mul, ← mul_sum, down_one hw he, mul_one, mul_comm] at h

/-- A uniform strict bound exists because the set of eligible edges is finite. -/
lemma uniform_strict (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (hab : A ≤ B) (hb1 : 1 < B) (hk : k < I.card) :
    ∃ b : ℝ, 0 ≤ b ∧ b < B ∧ ∀ E ∈ I.powersetCard (k+1), ∀ x ∈ E,
      down w I k E x * E.card ≤ b := by
  let D : Finset ((Σ _ : Finset α, α)) := (I.powersetCard (k+1)).sigma fun E => E
  let f := fun q : (Σ _ : Finset α, α) => down w I k q.1 q.2 * q.1.card
  obtain ⟨E,he⟩ := powersetCard_nonempty.mpr (show k+1 ≤ I.card from hk)
  have hpos := (mem_powersetCard.mp he).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
  have hn : D.Nonempty := ⟨⟨E,x⟩, mem_sigma.mpr ⟨he,hx⟩⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image D f hn
  obtain ⟨h1,h2⟩ := mem_sigma.mp hq
  exact ⟨f q, mul_nonneg (down_pos hw h1 h2).le (Nat.cast_nonneg _),
    down_strict hw hb hab hb1 h1 h2, fun F hf y hy =>
      hmax ⟨F,y⟩ (mem_sigma.mpr ⟨hf,hy⟩)⟩

lemma strict_loss (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (ha : 1 ≤ A) (hab : A ≤ B) (hb1 : 1 < B) (hk : 2*k+1 ≤ I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hwit : witnesses C L) (hflow : expands w I k C L) :
    ∃ a, a < A*B ∧ R w I k C L ≤ a*S₀ w I k C L := by
  obtain ⟨b,hb0,hlt,hu⟩ := uniform_strict hw hb hab hb1 (show k < I.card by omega)
  refine ⟨A*b,mul_lt_mul_of_pos_left hlt (by linarith),
    loss_le hw hc hl (mul_nonneg (by linarith) hb0) hflow ?_⟩
  intro E he T ht hd
  apply local_from_bound hw hb ha hb0 hk hc hl hwit he ht hd
  rw [missDown_eq, sum_mul, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => hu E (hc he) x (mem_filter.mp hx).1

lemma upper_closed (hw : ∀ i ∈ I, 1 ≤ w i) (hc : C ⊆ I.powersetCard (k+1))
    (hr : R w I k C L ≤ 0) (he : E ∈ C) {x : α} (hx : x ∈ E) : E.erase x ∈ L := by
  by_contra hn
  have nn (F) (hf : F ∈ C) (y) (hy : y ∈ bad F L) :=
    down_pos hw (hc hf) (mem_filter.mp hy).1
  apply not_lt_of_ge hr
  unfold R
  simp_rw [missDown_eq]
  refine sum_pos' (fun F hf => mul_nonneg (wt_pos hw (mem_powersetCard.mp (hc hf)).1).le
    (sum_nonneg fun y hy => (nn F hf y hy).le)) ?_
  exact ⟨E,he,mul_pos (wt_pos hw (mem_powersetCard.mp (hc he)).1)
    (sum_pos (nn E he) ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩)⟩

lemma lower_closed (hw : ∀ i ∈ I, 1 ≤ w i) (hl : L ⊆ I.powersetCard k)
    (hs : S₀ w I k C L ≤ 0) (ht : T ∈ L) {x : α} (hx : x ∈ I \ T) : insert x T ∈ C := by
  by_contra hn
  have nn (F) (hf : F ∈ L) (y) (hy : y ∈ exits I F C) :=
    up_pos hw (hl hf) (mem_filter.mp hy).1
  apply not_lt_of_ge hs
  unfold S₀
  simp_rw [missUp_eq]
  refine sum_pos' (fun F hf => mul_nonneg (wt_pos hw (mem_powersetCard.mp (hl hf)).1).le
    (sum_nonneg fun y hy => (nn F hf y hy).le)) ?_
  exact ⟨T,ht,mul_pos (wt_pos hw (mem_powersetCard.mp (hl ht)).1)
    (sum_pos (nn T ht) ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩)⟩

end PT.Rank
