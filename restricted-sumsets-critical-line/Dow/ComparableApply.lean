module

public import Dow.Comparable
public import Dow.ComparableEndpoint

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Apply the comparable-size inverse theorem with the two possible choices
of the second set. -/
open Finset
open scoped Pointwise
namespace Dow
open Comparable
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {r k : ℕ}

private lemma row_neg (A B : Finset (ZMod p)) (x : ZMod p) :
    row (-A) Bᶜ x = #(A.filter fun i => x-i ∈ B) := by
  apply card_bij' (fun i _ => -i) (fun i _ => -i) <;>
    simp [sub_eq_add_neg]

private lemma row_neg_swap (A B : Finset (ZMod p)) (x : ZMod p) :
    row (-A) Bᶜ x = row (-B) Aᶜ x := by
  rw [row_neg,row_neg]
  apply card_bij' (fun i _ => x-i) (fun i _ => x-i) <;>
    simp [and_comm]

theorem comparable_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hr : 0 < r) (hk : 10^1500*r ≤ k) (hkx : k ≤ #X) (hkb : k ≤ min #D #Y)
    (hx' : #X ≤ 10^25*k) (hb' : min #D #Y ≤ 10^25*k)
    (hxy : #X ≤ #Y) (hs : #D + #X + #Y = p + 2*r + 2)
    (hinv : ∀ A B H : Finset (ZMod p),
      0 < r → 10^1500*r ≤ k → k ≤ #A → k ≤ #B →
      #A ≤ 10^25*k → #B ≤ 10^25*k →
      #H + 2*r+2 = #A + #B → #H + max #A #B ≤ p →
      (∀ x ∈ A, row B H x ≤ r) →
      ∃ (x y t : ZMod p) (l m : ℕ), t ≠ 0 ∧
        1000*l ≤ 1000*#A+k ∧ 1000*m ≤ 1000*#B+k ∧ A ⊆ arc x t l ∧
        (∀ b ∈ B, 10^6 * row A H b ≤ k → b ∈ arc y t m) ∧
        10000 * #(B \ arc y t m) ≤ k) : False := by
  have hpD := card_le_univ D
  have hpY := card_le_univ Y
  rw [ZMod.card] at hpD hpY
  have hu : #D + #X + #Y ≤ p + 1 + 2*r := by
    by_cases h : #D ≤ #Y
    · have hrow : ∀ x ∈ X, row (-D) Yᶜ x ≤ r := by
        intro x hxx
        rw [row_neg]
        exact hd.row x hxx
      have hh : #Yᶜ = p - #Y := by rw [card_compl,ZMod.card]
      have he : #(-D) = #D := card_neg _
      obtain ⟨_,_,_,_,_,ht,hl,hm,ha,_,hb⟩ := hinv X (-D) Yᶜ hr hk hkx
        (by omega) hx' (by omega) (by omega) (by omega) hrow
      exact comparable_labels_upper hx hy hd ht hl hm ha hb (by omega) hkx (by omega) (by omega)
    · have hrow : ∀ x ∈ X, row (-Y) Dᶜ x ≤ r := by
        intro x hxx
        rw [row_neg_swap,row_neg]
        exact hd.row x hxx
      have hh : #Dᶜ = p - #D := by rw [card_compl,ZMod.card]
      have he : #(-Y) = #Y := card_neg _
      obtain ⟨x,y,t,l,m,ht,hl,hm,ha,hgood,_⟩ := hinv X (-Y) Dᶜ hr hk hkx
        (by omega) hx' (by omega) (by omega) (by omega) hrow
      have hb : -Y ⊆ arc y t m := by
        intro b hb
        apply hgood b hb
        have hcol := hd.col (-b) (by simpa using hb)
        have hle : row X Dᶜ b ≤ r := by
          apply le_trans _ hcol
          apply card_le_card_of_injOn (fun a => b+a) _ (add_right_injective b).injOn
          intro a ha'
          obtain ⟨ha',hd'⟩ := mem_filter.mp ha'
          exact mem_filter.mpr ⟨by simpa using hd',by simpa using ha'⟩
        omega
      exact comparable_summands_upper hx hy hd ht ha hb (by omega)
  omega
end Dow
