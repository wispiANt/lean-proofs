module

public import Dow.Comparable
public import Dow.ComparableArc

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow.Comparable
variable {p : ℕ} [Fact p.Prime]

lemma cover_row (B H : Finset (ZMod p)) (x a : ZMod p) {t : ZMod p} (ht : t ≠ 0)
    {l : ℕ} (hl : l ≤ p) :
    #(arc (x+(l:ZMod p)*t-a) t (p-l) ∩ B) ≤ row B H a + #(H \ arc x t l) := by
  let T := arc (x+(l:ZMod p)*t-a) t (p-l) ∩ B
  have hh : #(T.filter fun z => a+z ∈ H) ≤ #(H \ arc x t l) := by
    apply card_le_card_of_injOn (fun z => a+z)
    · intro z hz
      obtain ⟨hz,hH⟩ := mem_filter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp (mem_inter.mp hz).1
      refine mem_sdiff.mpr ⟨hH,?_⟩
      rw [mem_arc_iff_val ht hl]
      rw [show a + (x + (l:ZMod p)*t-a + i*t) - x = (↑(l+i : ℕ) : ZMod p)*t by
        push_cast; ring, mul_div_cancel_right₀ _ ht, ZMod.val_natCast_of_lt (by omega)]
      omega
    · exact fun _ _ _ _ e => add_left_cancel e
  have hb : #(T.filter fun z => a+z ∉ H) ≤ row B H a :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  change #T ≤ _
  have h := T.card_filter_add_card_filter_not (fun z => a+z ∈ H)
  omega

lemma contain (A B H : Finset (ZMod p)) {k : ℕ}
    (hk : 10^8 ≤ k) (ha : k ≤ 2*#A) (hb : k ≤ #B)
    (hh : 10000 * #H ≤ 10000 * (#A + #B) + k)
    (hgap : 2*p ≥ 3*#H) (hp : #H+k ≤ p)
    (hrow : ∀ x ∈ A, 10^6 * row B H x ≤ k)
    {x t : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l ≤ p)
    (hi : 10^6 * (#(H \ arc x t l) + #(arc x t l \ H)) ≤ k) :
    ∃ a m, 1000*m ≤ 1000*#A+k ∧ A ⊆ arc a (-t) m := by
  let z := x+(l:ZMod p)*t
  let S := A.image fun y => z-y
  have hs : #S = #A := card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)
  have hc := card_arc (x := x) ht hl
  have h₁ := card_le_card_sdiff_add_card (s := arc x t l) (t := H)
  have hl' : p ≤ 4*(p-l) := by omega
  have he : ∀ y ∈ S, #(arc y t (p-l) ∩ B) ≤ k / 500000 := by
    intro y hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hy
    have := hrow a ha'
    exact (cover_row B H x a ht hl).trans (by omega)
  have hsize := cover_bound S B ht hl' he
  obtain ⟨b,m,hsub,hm⟩ := gap S (card_pos.mp (by omega)) ht
    (l := p-l) (by omega) (by omega) (by omega)
  refine ⟨z-b,m,by omega,?_⟩
  intro y hy
  obtain ⟨j,hj,ej⟩ := mem_arc.mp (hsub (mem_image_of_mem _ hy))
  refine mem_arc.mpr ⟨j,hj,?_⟩
  change b + (j:ZMod p)*t = z-y at ej
  linear_combination -ej

def NearStatement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ H F : Finset (ZMod p), 2 ≤ #F → 10^25 * #F ≤ #H → 10^25 * #F + #H ≤ p →
    (∀ x ∈ F, ∀ y ∈ F, 1000 * loss H (x-y) ≤ 1002 * (#F - 1)) →
    ∃ (x t : ZMod p) (l : ℕ), t ≠ 0 ∧ l ≤ p ∧ #(H \ arc x t l) + #(arc x t l \ H) ≤ 2000 * #F

/-- Comparable case of the elementary argument with its only structural input isolated. -/
theorem comparable (np : NearStatement p) (A B H : Finset (ZMod p)) {k r : ℕ}
    (hr : 0 < r) (hk : 10^1500*r ≤ k) (ha : k ≤ #A) (hb : k ≤ #B)
    (ha' : #A ≤ 10^25*k) (hb' : #B ≤ 10^25*k)
    (hh : #H + 2*r+2 = #A + #B) (hgap : #H + max #A #B ≤ p)
    (hrow : ∀ x ∈ A, row B H x ≤ r) :
    ∃ (x y t : ZMod p) (l m : ℕ), t ≠ 0 ∧ 1000*l ≤ 1000*#A+k ∧ 1000*m ≤ 1000*#B+k ∧
      A ⊆ arc x t l ∧ (∀ b ∈ B, 10^6 * row A H b ≤ k → b ∈ arc y t m) ∧
      10000 * #(B \ arc y t m) ≤ k := by
  obtain ⟨F,hf,hk',hn⟩ := prepare A B H hr hk ha hb ha' hb' hh hgap hrow
  obtain ⟨x,t,l,ht,hl,hi⟩ := np H F hf (by omega) (by omega) hn
  have hi' : 10^6 * (#(H \ arc x t l) + #(arc x t l \ H)) ≤ k := by omega
  obtain ⟨u,i,hu,hA⟩ := contain A B H (k := k) (by omega) (by omega) hb
    (by omega) (by omega) (by omega) (fun y hy => by have := hrow y hy; omega) ht hl hi'
  let C := B.filter fun b => 10^6 * row A H b ≤ k
  have hbad : #(bad B A H) ≤ #A*r := by rw [count']; simpa using sum_le_sum hrow
  have hC : 10000 * #(B \ C) ≤ k := by
    have he : B \ C = B.filter fun b => k < 10^6 * row A H b := by
      ext b
      simp [C]
      tauto
    rw [he]
    have h := discard B A H (10^6) k
    have hm := Nat.mul_le_mul_right r ha'
    rw [mul_assoc, mul_comm k r] at hm
    have hsmall := Nat.mul_le_mul_right k (show 10^35 * r ≤ k by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    rw [mul_assoc]
    rw [mul_assoc] at hsmall
    omega
  have hs := card_le_card_sdiff_add_card (s := B) (t := C)
  obtain ⟨v,j,hv,hB⟩ := contain C A H (k := k) (by omega) (by omega) ha
    (by omega) (by omega) (by omega) (fun _ hy => (mem_filter.mp hy).2) ht hl hi'
  have ht' : #C ≤ #B := card_filter_le _ _
  refine ⟨u,v,-t,i,j,neg_ne_zero.mpr ht,hu,by omega,hA,
    fun b hb' h => hB (mem_filter.mpr ⟨hb',h⟩),?_⟩
  exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff Subset.rfl hB))).trans hC

end Dow.Comparable
