module
public import Mathlib.Tactic
public section

namespace LoomMoments
open Finset

variable {α : Type*} [DecidableEq α]

/-- If r−1 exact edges meet at v, any two opposite v-edges that cover
the same remaining family A must coincide. Apply with r = n + 1. -/
theorem star_unique {n : ℕ} (v : α) (F : Fin n → Finset α)
    (A : Finset (Finset α)) (b c : Finset α)
    (hb : b.card = n+1) (hc : c.card = n+1) (vb : v ∈ b) (vc : v ∈ c)
    (cover : ∀ s : Finset α, (∀ e ∈ A, ∃ x ∈ e, x ∈ s) → n+1 ≤ s.card)
    (size : ∀ e ∈ A, (e : Finset α).card = n+1)
    (sep : ∀ i j x, x ∈ F i → x ∈ F j → x ≠ v → i = j)
    (sb : ∀ i x, x ∈ F i → x ∈ b → x = v)
    (sc : ∀ i x, x ∈ F i → x ∈ c → x = v)
    (meet : ∀ e ∈ A, ∀ i, ∃ x ∈ e, x ∈ F i)
    (mb : ∀ e ∈ A, ∃ x ∈ e, x ∈ b) (mc : ∀ e ∈ A, ∃ x ∈ e, x ∈ c) :
    b = c := by
  have h : n+1 ≤ (b ∩ c).card := by
    apply cover
    intro e he
    by_cases hv : v ∈ e
    · exact ⟨v,hv,mem_inter.mpr ⟨vb,vc⟩⟩
    choose f hf hF using meet e he
    have inj : Function.Injective f := by
      intro i j h
      exact sep i j (f i) (hF i) (h.symm ▸ hF j) (fun h' => hv (h' ▸ hf i))
    let s := univ.image f
    have hs : s.card = n := by simp [s,card_image_of_injective _ inj]
    obtain ⟨x,hx,xb⟩ := mb e he
    obtain ⟨y,hy,yc⟩ := mc e he
    have hx' : x ∉ s := by
      intro hh
      obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      exact hv ((sb i _ (hF i) xb) ▸ hx)
    have hy' : y ∉ s := by
      intro hh
      obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      exact hv ((sc i _ (hF i) yc) ▸ hy)
    have sub : insert x s ⊆ e := by
      apply insert_subset hx
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact hf i
    have eq := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem hx',hs,size e he])
    have xy := (mem_insert.mp (show y ∈ insert x s from eq.symm ▸ hy)).resolve_right hy'
    exact ⟨x,hx,mem_inter.mpr ⟨xb,xy ▸ yc⟩⟩
  exact (eq_of_subset_of_card_le inter_subset_left (hb ▸ h)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hc ▸ h))

end LoomMoments
