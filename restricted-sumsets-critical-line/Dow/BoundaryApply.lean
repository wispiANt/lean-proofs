module

public import Dow.BoundarySmall
public import Dow.PeriodMain
public import Dow.TrimRun

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {r : ℕ}

/-- Uniform logarithmic version of the unbalanced case. -/
theorem narrow_log (hd : Degree X Y D r)
    (hbad : p+1+2*r < #D+#X+#Y) (hm : r+2 ≤ #X) (hr : #X < 2*r)
    (hlo : 10^25*#X ≤ #D) (hhi : 10^25*#X + #D ≤ p)
    (hlog : 10^9*(Nat.log 2 p+2)*r ≤ min #D (p-#D)) : False := by
  have hv : 2 ≤ #X := by omega
  have hp (i : ZMod p) (hi : i ∈ X) (j : ZMod p) (hj : j ∈ X) :
      1000 * loss D (i-j) ≤ 1002 * (#X-1) := by
    have := row_loss hd hbad hi hj
    omega
  obtain ⟨t,L,ht,hL,hL',hend,hS⟩ := near_scale D X hv hlo hhi hp
  obtain ⟨x,l,hl,he⟩ := near_smooth D t _ _ ht hv hlo hhi hL hL' hend hS
  obtain ⟨b,hb,s,hs,hs',hb'⟩ := near_span ht hv hlo hhi hp hL hL' hend hS
  let U := (range (s+1)).filter fun i : ℕ => b+i • t ∈ X
  have hu : #X ≤ #U := by
    apply le_trans _ (card_image_le (f := fun i : ℕ => b+i • t) (s := U))
    apply card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp (hb' ha)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by rwa [nsmul_eq_mul]⟩,
      by rw [nsmul_eq_mul]⟩
  have hu' : ∀ i ∈ U, loss D (i • t) + 2 ≤ #U := by
    intro i hi
    have h := row_loss hd hbad (mem_filter.mp hi).2 hb
    rw [add_sub_cancel_left] at h
    exact h.trans hu
  have hu0 : U ⊆ range (s+1) := filter_subset _ _
  have hus := card_le_card hu0
  rw [card_range] at hus
  have hss : 0 < s := by omega
  let I := arc x t l
  let J := arc (x+l • t) t (p-l)
  have hi : #I = l := card_arc ht hl
  have hdj : Disjoint I J := Trim.pieces x ht (by omega)
  have hex : #(D ∩ J) ≤ 2000*#X := by
    have hh : D ∩ J ⊆ D \ I := fun _ h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).1,disjoint_left.mp hdj.symm (mem_inter.mp h).2⟩
    exact (card_le_card hh).trans (by unfold I; omega)
  have hey : #(Dᶜ ∩ I) ≤ 2000*#X := by
    have hh : Dᶜ ∩ I ⊆ I \ D := fun _ h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).2,mem_compl.mp (mem_inter.mp h).1⟩
    exact (card_le_card hh).trans (by unfold I; omega)
  have h1 := le_card_sdiff D I
  have h2 := le_card_sdiff I D
  change #(D \ I) + #(I \ D) ≤ _ at he
  have hsize : (Nat.log 2 p+1+1)*(2000000*s) + 2000*#X ≤ 10^9*(Nat.log 2 p+2)*r := by
    have h3 := Nat.mul_le_mul_left (Nat.log 2 p+2) (show s ≤ 3*r by omega)
    have h4 := Nat.mul_le_mul_right r (show 1 ≤ Nat.log 2 p+2 by omega)
    nlinarith only [h3,h4,hr]
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  exact Trim.impossible D ht hss hu0 (mem_filter.mpr ⟨mem_range.mpr (by omega),hs'⟩)
    hu' (Nat.log 2 p + 1) (by omega) (by omega) (by omega) hl hdj.symm hex hey
    (by omega) (by omega)

theorem row_minimum (hx : X.Nonempty) (hd : Degree X Y D r)
    (hbad : p+1+2*r < #D+#X+#Y) : r+2 ≤ #X := by
  obtain ⟨x,hx⟩ := hx
  let A := Y.image (fun y => x-y)
  have ha : #A = #Y := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hi : #(D ∩ A) ≤ r := by
    apply le_trans _ (hd.row x hx)
    apply card_le_card
    intro i hi
    obtain ⟨hi, hs⟩ := mem_inter.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨hi, by simpa using hy⟩
  have hu := card_le_univ (D ∪ A)
  rw [ZMod.card] at hu
  have := card_union_add_card_inter D A
  omega

theorem narrow_case (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hlo : 10^25*#X ≤ #D) (hhi : 10^25*#X + #D ≤ p)
    (hr : 2*r ≤ #X ∨ 24*r*r ≤ #D) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  by_contra! hbad
  have hm := row_minimum hx hd hbad
  obtain ⟨t,ht,b,_,l,hl,_,hs⟩ := near_V D X (by omega) hlo hhi (by
    intro i hi j hj
    have := row_loss hd hbad hi hj
    omega)
  apply hbad.not_ge
  apply narrow_upper_of_span hx hy hd ht (by omega) hs hl (by omega)
  by_cases h : 2*r ≤ #X
  · exact Or.inl ⟨h,by omega⟩
  right
  have h' := hr.resolve_left h
  have := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge h)
  nlinarith

end Dow
