module

public import Bajnok.Grid

@[expose] public section

open Finset
namespace Bajnok

/-- Base 2r digits for the partial coset when h = 2r(2v+1).
At the two boundary digits use intervals offset by v, so that doubling
the upper boundary gives the same interval of sums modulo h. -/
def digits (r v : ℕ) : Grid :=
  (Ico 1 r ×ˢ range (2*v+1)) ∪ ({0} ×ˢ range (v+1)) ∪ ({r} ×ˢ Icc v (2*v))

variable {r v : ℕ}

lemma digits_mem {p : ℕ × ℕ} : p ∈ digits r v ↔
    (1 ≤ p.1 ∧ p.1 < r) ∧ p.2 < 2*v+1 ∨
    p.1 = 0 ∧ p.2 < v+1 ∨ p.1 = r ∧ v ≤ p.2 ∧ p.2 ≤ 2*v := by
  simp only [digits,mem_union,mem_product,mem_Ico,mem_singleton,mem_range,mem_Icc,or_assoc]

lemma digits_card (hr : 0 < r) : (digits r v).card = r*(2*v+1)+1 := by
  unfold digits
  rw [card_union_of_disjoint,card_union_of_disjoint]
  · simp only [card_product,Nat.card_Ico,Nat.card_Icc,card_range,card_singleton,one_mul]
    rw [Nat.sub_mul,one_mul]
    have : 2*v+1 ≤ r*(2*v+1) := by nlinarith
    omega
  all_goals
    simp only [disjoint_left,mem_union,mem_product,mem_singleton,mem_Ico]
    intros
    omega

lemma digits_sub (hr : 0 < r) : digits r v ⊆ box (2*r) (2*v+1) := by
  intro p hp
  rw [box_mem]
  have := digits_mem.mp hp
  omega

lemma boundary (hr : 0 < r) {p q : ℕ × ℕ}
    (hp : p ∈ digits r v) (hq : q ∈ digits r v)
    {j : ℕ} (e : pack (2*r) p + pack (2*r) q = 2*r*j)
    (hj : j = 0 ∨ j = 2*v ∨ j = 2*v+1 ∨ j = 4*v+1) : p = q := by
  have a := digits_mem.mp hp
  have b := digits_mem.mp hq
  unfold pack at e
  have cases : (p.1 + q.1 = 0 ∧ j = p.2 + q.2) ∨
      (p.1 + q.1 = 2*r ∧ j = p.2 + q.2 + 1) := by
    have ub : p.1 + q.1 ≤ 2*r := by omega
    have l : p.2 + q.2 ≤ j := by
      by_contra! h; nlinarith
    have u : j ≤ p.2 + q.2 + 1 := by
      by_contra! h; nlinarith
    rcases (show j = p.2+q.2 ∨ j = p.2+q.2+1 by omega) with eq|eq
    · left; exact ⟨by nlinarith,eq⟩
    · right; exact ⟨by nlinarith,eq⟩
  exact Prod.ext (by omega) (by omega)

lemma avoid_boundary (hr : 0 < r) {p q : ℕ × ℕ}
    (hp : p ∈ digits r v) (hq : q ∈ digits r v)
    (ne : pack (2*r) p ≠ pack (2*r) q) :
    let h := 2*r*(2*v+1)
    let s := (pack (2*r) p + pack (2*r) q) % h
    s ≠ 0 ∧ s ≠ 2*r*(2*v) := by
  let h := 2*r*(2*v+1)
  let x := pack (2*r) p + pack (2*r) q
  have l : x < h+h := Nat.add_lt_add (pack_lt (digits_sub hr hp)) (pack_lt (digits_sub hr hq))
  have eq : x = x%h ∨ x = x%h + h := by
    rcases lt_or_ge x h with b|b
    · exact Or.inl (Nat.mod_eq_of_lt b).symm
    right
    rw [Nat.mod_eq_sub_mod b,Nat.mod_eq_of_lt (show x-h < h by omega)]
    omega
  change x%h ≠ 0 ∧ x%h ≠ 2*r*(2*v)
  by_contra! bad
  apply ne
  apply congrArg (pack (2*r))
  have rhs : 2*r*(4*v+1) = 2*r*(2*v)+h := by unfold h; ring
  rcases (show x = 0 ∨ x = 2*r*(2*v) ∨ x = h ∨ x = 2*r*(4*v+1) by omega)
    with b|b|b|b
  · exact boundary hr hp hq (j := 0) (by simpa only [mul_zero] using b) (by omega)
  · exact boundary hr hp hq b (by omega)
  · exact boundary hr hp hq (j := 2*v+1) b (by omega)
  · exact boundary hr hp hq b (by omega)

lemma odd_upper {n N m k : ℕ} (hr : 0 < r) (hv : 0 < v)
    (e : n = N * (2*r*(2*v+1))) (hi : m ≤ n)
    (hm : m = k*(2*r*(2*v+1)) + r*(2*v+1)+1) : Upper n m (2*m-4) := by
  let h := 2*r*(2*v+1)
  have pos : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hk : k < N := by
    apply Nat.lt_of_mul_lt_mul_right (a := h)
    change k*(2*r*(2*v+1)) < N*(2*r*(2*v+1))
    omega
  let P := (digits r v).image (pack (2*r))
  have sub : P ⊆ range h := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (pack_lt (digits_sub hr hp))
  have size : P.card + k*h = m := by
    have inj : Set.InjOn (pack (2*r)) (digits r v : Set (ℕ × ℕ)) := by
      intro p hp q hq
      exact pack_inj (box_mem.mp (digits_sub hr hp)).1 (box_mem.mp (digits_sub hr hq)).1
    unfold P h
    rw [card_image_of_injOn inj,digits_card hr]
    omega
  rw [show 2*m-4 = (2*k+1)*h-2 by
    have : 2*m = (2*k+1)*h+2 := by unfold h; rw [hm]; ring
    omega]
  apply partial_upper e pos hk sub size (2*r*(2*v)) (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  intro x hx y hy ne
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact avoid_boundary hr hp hq ne

end Bajnok
#print axioms Bajnok.odd_upper
