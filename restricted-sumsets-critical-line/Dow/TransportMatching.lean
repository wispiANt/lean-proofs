module

public import Dow.Transport
public import Dow.Color

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! For matchings, a balanced relation spends the transport allowance
on its own support, apart from the slack contributed by the gap. -/

open Finset
open scoped Pointwise
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {X Y D A B : Finset G} {h : ℕ}

omit [Fintype G] in
theorem matching_diagonal (hd : Degree X Y D 1) {j a : G}
    (hj : j ∈ D) (ha : a ∈ D) (hne : j ≠ a) :
    loss (fiber X Y j) (j-a) = #(fiber X Y j) := by
  have h := diagonal_deficit hd hj (singleton_subset_iff.mpr ha) (by simpa)
  rw [sum_singleton, Nat.sub_self, zero_mul] at h
  exact Nat.le_antisymm (card_filter_le ..) (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero h))

private theorem matching_column (hd : Degree X Y D 1)
    (hg : Fintype.card G ≤ #X + #Y + h) {j a : G}
    (hj : j ∈ D) (ha : a ∈ D) (hne : j ≠ a) :
    ∑ i ∈ D, loss (fiber X Y i) (j-a) ≤
      2 * (#(fiber X Y j) + #(fiber X Y a)) + 2*h := by
  have he := mem_erase.mpr ⟨hne.symm,ha⟩
  have hb := transport hd hg hj ha
    ((erase_subset a (D.erase j)).trans (erase_subset _ _))
    (fun hj' => notMem_erase _ _ (mem_erase.mp hj').2) (notMem_erase _ _)
  rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ he]
  have hu := card_filter_le (fiber X Y j) (fun x => x+(j-a) ∉ fiber X Y j)
  have hv := card_filter_le (fiber X Y a) (fun x => x+(j-a) ∉ fiber X Y a)
  unfold loss at *
  omega

omit [Fintype G] in
private theorem matching_row (E : Finset G) {v : G → G} (hv : ∑ i ∈ A, v i = 0)
    {j : G} (hj : j ∈ A) (he : loss E (v j) = #E) :
    2 * #E ≤ ∑ i ∈ A, loss E (v i) := by
  have h := loss_sum E (A.erase j) v
  rw [← add_sum_erase _ _ hj] at hv ⊢
  rw [eq_neg_of_add_eq_zero_right hv, loss_neg, he] at h
  rw [he]
  omega

/-- Each pairing of a balanced relation gives an external slack estimate. -/
theorem matching_slack (hd : Degree X Y D 1)
    (hg : Fintype.card G ≤ #X + #Y + h)
    (hA : A ⊆ D) (hB : B ⊆ D) (hab : Disjoint A B)
    {f : G → G} (hf : Set.InjOn f A) (him : A.image f = B)
    (hv : ∑ j ∈ A, (j - f j) = 0) :
    ∑ i ∈ D \ (A ∪ B), ∑ j ∈ A, loss (fiber X Y i) (j - f j) ≤ 2 * #A * h := by
  let e := fun i => #(fiber X Y i)
  let w := fun i j => loss (fiber X Y i) (j - f j)
  have hfB {j} (hj : j ∈ A) : f j ∈ B := him ▸ mem_image_of_mem f hj
  have hne {j} (hj : j ∈ A) : j ≠ f j := by
    intro he
    exact disjoint_left.mp hab hj (he.symm ▸ hfB hj)
  have hrow : ∑ i ∈ A ∪ B, 2 * e i ≤ ∑ i ∈ A ∪ B, ∑ j ∈ A, w i j := by
    refine sum_le_sum ?_
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact matching_row _ hv hi (matching_diagonal hd (hA hi) (hB (hfB hi)) (hne hi))
    · rw [← him] at hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      apply matching_row _ hv hj
      rw [← loss_neg, neg_sub]
      exact matching_diagonal hd (hB (hfB hj)) (hA hj) (hne hj).symm
  have hcol : ∑ j ∈ A, ∑ i ∈ D, w i j ≤ ∑ j ∈ A, (2 * (e j + e (f j)) + 2*h) :=
    sum_le_sum fun j hj => matching_column hd hg (hA hj) (hB (hfB hj)) (hne hj)
  rw [sum_comm, ← sum_sdiff (union_subset hA hB), sum_add_distrib,
      ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← sum_image hf, him,
      ← sum_union hab] at hcol
  rw [← mul_sum] at hrow
  change (∑ i ∈ D \ (A ∪ B), ∑ j ∈ A, w i j) ≤ _
  rw [show 2 * #A * h = #A * (2*h) by ring]
  omega

/-- Once disjoint balanced relations are excluded, each layer injects. -/
theorem layer_bound (S : Finset G)
    (hex : ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → #A = #B →
      ∑ i ∈ A, i = ∑ i ∈ B, i → A.Nonempty → False) (k : ℕ) :
    (#S).choose k ≤ Fintype.card G := by
  rw [← card_powersetCard, ← card_univ]
  apply card_le_card_of_injOn (fun A => ∑ i ∈ A, i) (fun _ _ => mem_univ _)
  intro A ha B hb he
  obtain ⟨hA,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨hB,cb⟩ := mem_powersetCard.mp hb
  by_contra hn
  have h1 := sum_sdiff (inter_subset_left (s₁ := A) (s₂ := B)) (f := id)
  have h2 := sum_sdiff (inter_subset_right (s₁ := A) (s₂ := B)) (f := id)
  rw [sdiff_inter_self_left] at h1
  rw [sdiff_inter_self_right] at h2
  apply hex (A \ B) (sdiff_subset.trans hA) (B \ A) (sdiff_subset.trans hB)
  · exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').1
  · rw [← sdiff_inter_self_left A B, ← sdiff_inter_self_right B A,
      card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right, ca, cb]
  · exact add_right_cancel (h1.trans (he.trans h2.symm))
  · by_contra! hem
    exact hn (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hem) (by omega))

variable {p : ℕ} [Fact p.Prime]

theorem prime_loss_pos (E : Finset (ZMod p)) (hE : E.Nonempty) (hp : #E < p)
    {t : ZMod p} (ht : t ≠ 0) : 0 < loss E t := by
  by_contra! h
  have hs : E + ({t,0} : Finset (ZMod p)) ⊆ E := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · by_contra h'
      exact h.not_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h'⟩⟩)
    · simpa
  have hc := (ZMod.cauchy_davenport (Fact.out : p.Prime) hE
    (insert_nonempty t {0})).trans (card_le_card hs)
  rw [card_insert_of_notMem (by simpa),card_singleton] at hc
  omega

theorem matching_critical {X Y D : Finset (ZMod p)} (hd : Degree X Y D 1)
    (hg : p ≤ #X + #Y) {a : ZMod p} (ha : a ∈ D)
    (hn : (fiber X Y a).Nonempty) (hp : #(fiber X Y a) < p) (k : ℕ) :
    (#D-1).choose k ≤ p := by
  rw [← card_erase_of_mem ha]
  refine le_trans ?_ (ZMod.card p).le
  refine layer_bound _ ?_ k
  intro A hA B hB hab hc he hne
  let e := equivOfCardEq hc
  let f : ZMod p → ZMod p := fun j => if hj : j ∈ A then (e ⟨j,hj⟩).val else 0
  have hf : Set.InjOn f A := by
    intro x hx y hy hxy
    simp only [f, dite_eq_left (show x ∈ A from hx), dite_eq_left (show y ∈ A from hy)] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  have him : A.image f = B := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      simpa only [f,dite_eq_left hj] using (e ⟨j,hj⟩).property
    · rw [card_image_of_injOn hf,hc]
  have hv : ∑ j ∈ A, (j-f j) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero, he, ← him, sum_image hf]
  have hs := matching_slack hd (h := 0) (by simpa using hg)
    (hA.trans (erase_subset _ _)) (hB.trans (erase_subset _ _)) hab hf him hv
  have ha' : a ∈ D \ (A ∪ B) := by
    exact mem_sdiff.mpr ⟨ha, fun h' => notMem_erase _ _ (union_subset hA hB h')⟩
  obtain ⟨j,hj⟩ := hne
  have ht : j - f j ≠ 0 := sub_ne_zero.mpr (fun h' =>
    disjoint_left.mp hab hj (h'.symm ▸ (show f j ∈ B from him ▸ mem_image_of_mem f hj)))
  have hl := prime_loss_pos _ hn hp ht
  have hu := (single_le_sum (f := fun j => loss (fiber X Y a) (j-f j))
    (fun _ _ => Nat.zero_le _) hj).trans
    ((single_le_sum (fun _ _ => Nat.zero_le _) ha').trans hs)
  omega

end Dow
