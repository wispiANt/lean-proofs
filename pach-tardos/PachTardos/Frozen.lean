module

public import PachTardos.FreePair

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}


lemma Off.color_eq (h : Off k x y) (hi : i ≠ k) (hj : j ≠ k) :
    color i j x = color i j y := by rw [color,color,h i hi,h j hj]

lemma Off.fee_eq (h : Off k x y) (hi : i ≠ k) (hj : j ≠ k) :
    fee i j x e = fee i j y e := by rw [fee,fee,h.color_eq hi hj]

lemma closed_move (ha : a ≠ u i) (hx : x ∈ compress u i a A) (he : x i = a) :
    update x i (u i) ∈ compress u i a A := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  unfold move at he ⊢
  split at he <;> rename_i h
  · rw [update_self] at he
    exact (ha he.symm).elim
  rw [if_neg h]
  have hh : update y i (u i) ∈ A := by by_contra hn;exact h ⟨he,hn⟩
  have hv := comp_mem (u := u) (a := a) hh
  simpa [move,ha.symm] using hv

lemma frozen_left (hb : valid b) (h : Bits b i j) (he : e < 2) (hs : s ≤ (ordinary b i j).card)
    (ha : a ≠ u i) (hc : compress u i a A = parity i j z s e) : False := by
  obtain ⟨E,hE,hE'⟩ := exists_subset_card_eq hs
  obtain ⟨v,hv⟩ := h.flip.choose_left (update z i a) he
  let w := update (update z i a) j v
  have hw : color i j w = e := by simpa [color,Nat.add_comm,w] using hv
  obtain ⟨x,hx,ho⟩ := realize hb.2 z w hE
  have hi := ho i not_left
  have hj := ho j not_right
  have hx' : dist (ordinary b i j) x z = s := (congrArg card hx).trans hE'
  have hh : color i j x = e := by rw [color,hi,hj];exact hw
  have h0 : x ∈ compress u i a A := by rw [hc,mem_parity,hx'];simp [fee,hh]
  have he' : x i = a := by rw [hi]; simp [w,h.ne]
  have h1 := closed_move ha h0 he'
  have hn : color i j (update x i (u i)) ≠ e := by
    rw [← hh]
    exact h.differ (by simp [he',ha.symm]) (update_of_ne h.ne.symm _ _)
  rw [hc,mem_parity,(change_off _ _).dist_eq not_left,hx',fee,if_neg hn] at h1
  omega

lemma parity_comm (i j : Fin n) (z : Word b) (s e : ℕ) :
    parity i j z s e = parity j i z s e := by
  have hh : ordinary b i j = ordinary b j i := by ext; simp [ordinary];tauto
  ext x
  rw [mem_parity,mem_parity,hh,fee,fee,color,color,Nat.add_comm (x i).val]

lemma parity_free {d : Fin (b k)} (hk : k ∉ binary b) (h : Bits b i j)
    (hc : compress u k d A = parity i j z s e) : A = parity i j z s e := by
  have hi : i ≠ k := fun he => hk (he ▸ mem_binary.mpr h.left)
  have hj : j ≠ k := fun he => hk (he ▸ mem_binary.mpr h.right)
  refine eq_of_subset_of_card_le ?_ (by rw [← hc,card_compress])
  intro x hx
  have hh := comp_mem (u := u) (a := d) hx
  rw [hc,mem_parity,move_off.dist_eq (mt (@ordinary_sub _ b i j k) hk),
    move_off.fee_eq hi hj] at hh
  exact mem_parity.mpr hh

structure Layout (b : Sizes n) (i j k : Fin n) (J : Finset (Fin n)) (t s : ℕ) : Prop where
  valid : valid b
  bits : Bits b i j
  ik : i ≠ k
  jk : j ≠ k
  out : k ∉ J
  ord : ordinary b i j = insert k J
  size : J.card+2 = t+2*s
  many : 2 ≤ t
end PT.W
