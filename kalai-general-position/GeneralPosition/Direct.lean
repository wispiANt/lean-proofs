module

public import GeneralPosition.PrivatePairs
public import GeneralPosition.Budget

@[expose] public section

open Finset Classical
namespace Cascade.Failure.Receiver
open Scalar
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
    {Y S P A : Finset (Point d)} {i : Fin r} {c : ℕ}
    (W : f.Receiver J Y S i c)

include W in
theorem direct {b M : ℕ} (hb : transverse f.X f.x ≤ b)
    (hr : Ready (f := f) (J := J) (Y := Y) (S := S) (i := i) P)
    (ha : A ⊆ P) (hc : Row.Input f.x S A)
    (hm : M+1+rowRank (S : Set (Point d)) ≤ P.card) :
    let t := (S ∩ f.strict J Y).card
    (M+1)*c*(c+1) ≤ cap b c ∧
    (M+1)*c*(c+1) ≤ t*(t-1) + 2*(c+1)*(b-c) := by
  have hp := hr.1.trans (sdiff_subset_sdiff W.ground Subset.rfl)
  obtain ⟨E⟩ := W.row.change_exists (ha.trans hp) hc
  have he := E.common ha hp Subset.rfl c (fun B hB F =>
    ⟨F.inside,Nat.le_of_succ_le_succ (by have := ready_change (W := W) hr hB F; rw [F.drop_size] at this; omega)⟩)
  obtain ⟨p,hp',I,hi,hI⟩ := E.many ha hp
  have hs : c ≤ rowRank (S : Set (Point d)) := by
    obtain ⟨_,L,hl⟩ := hr
    exact W.floor.at_row W.member hl W.sub
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_union_left _ h'))
      sdiff_subset W.row.supp
  have hd := tsub_le_tsub hb hs
  constructor
  · have hle := he.trans (min_le_right _ _)
    rw [mul_assoc (M+1),mul_comm (M+1)]
    exact (Nat.mul_le_mul_left _ (show M+1 ≤ P.card-rowRank (S : Set (Point d)) by omega)).trans
      (hle.trans (Nat.mul_le_mul hd (Nat.add_le_add_right hd _)))
  have hex (B) (h : B ∈ I) : ∃ D, D.card = c+1 ∧ ∃ F : W.row.Change B,
      D ⊆ F.drop ∧ F.Tight p := by
    obtain ⟨hB,F,hF⟩ := hI B h
    obtain ⟨D,hD,hc⟩ := exists_subset_card_eq (ready_change (W := W) hr hB F)
    exact ⟨D,hc,F,hD,hF⟩
  choose! D hD using hex
  have hx : Cascade.excess (W.row.profile f.X) S ≤ b-c :=
    (Nat.le_sub_of_add_le (W.row.profile_excess W.row.supp W.row.sub)).trans hd
  apply (Nat.mul_le_mul_right (c+1) (Nat.mul_le_mul_right c
    (show M+1 ≤ I.card by omega))).trans
  apply private_pairs _ _ _ I D c _ hx
  · intro B h
    obtain ⟨_,F,hF,_⟩ := hD B h
    exact hF.trans F.inside
  · exact fun B h => (hD B h).1
  · intro B h u hu v hv
    obtain ⟨_,F,hF,_⟩ := hD B h
    exact F.tied (hF hu) (hF hv)
  · intro B hB C hC u hu v hv hn hu' hv'
    obtain ⟨_,F,hF,ht⟩ := hD B hB
    obtain ⟨_,G,hG,ht'⟩ := hD C hC
    exact hp'.unique_pair (hI B hB).1 (hI C hC).1 ht ht'
      (hF hu) (hF hv) hn (hG hu') (hG hv')
  intro B hB C hC hn u hu
  obtain ⟨_,F,hF,_⟩ := hD B hB
  obtain ⟨_,G,hG,_⟩ := hD C hC
  obtain ⟨hu,hv⟩ := mem_inter.mp hu
  exact mem_inter.mpr ⟨F.inside (hF hu),two_changes (W := W) hr
    (hI B hB).1 (hI C hC).1 F G hn (hF hu) (hG hv)⟩

end Cascade.Failure.Receiver
