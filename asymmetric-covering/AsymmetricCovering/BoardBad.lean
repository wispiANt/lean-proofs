module
public import AsymmetricCovering.Universe
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 2048

/-! Exceptional vertices for both line-incidence systems. -/
@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section
variable {I A J K W : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable (F : Frame I A K) (t : W → K)
abbrev LV (J I A K W : Type) := Web.Vertex (J × Space I K) A (J × Space I K) W

def badLines (a : A) : Finset (LV J I A K W) :=
  (univ.image ((lineWeb F J).line a)).biUnion fun l =>
    (univ.filter (fun w => t w = height F a l.2)).image (fun w => Sum.inr (w,a,l))

def badVertices (J : Type) [Fintype J] [DecidableEq J] (a₀ : A) : Finset (LV J I A K W) :=
  ((univ.image ((lineWeb F J).line a₀)).image Sum.inl) ∪ univ.biUnion (badLines F t)

theorem bad_size (a₀ : A) (q : ℕ) (ht : ∀ k, (univ.filter fun w => t w = k).card ≤ q) :
    (badVertices F t J a₀).card * Fintype.card K ≤
      (1 + q * Fintype.card A) * Fintype.card (J × Space I K) := by
  let n := Fintype.card (J × Space I K)
  have hb (a : A) : (badLines F t (J := J) a).card * Fintype.card K ≤ q * n := by
    let L := univ.image ((lineWeb F J).line a)
    have hu (l : J × Space I K) (_ : l ∈ L) :
        ((univ.filter (fun w => t w = height F a l.2)).image
          (fun w => (Sum.inr (w,a,l) : LV J I A K W))).card ≤ q := card_image_le.trans (ht _)
    apply (Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum hu))).trans
    rw [sum_const,smul_eq_mul,Nat.mul_comm _ q,Nat.mul_assoc]
    exact le_of_eq (congrArg (q * ·) (lines_count F J a))
  unfold badVertices
  apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
  rw [Nat.add_mul,Nat.add_mul 1,Nat.one_mul]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_right _ card_image_le).trans (lines_count F J a₀).le
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum (s := univ) (fun a _ => hb a)).trans
    rw [sum_const,smul_eq_mul,card_univ,← Nat.mul_assoc,Nat.mul_comm _ q]

theorem good_point (a₀ : A) (x : J × Space I K) (hx : Sum.inl x ∉ badVertices F t J a₀) :
    first x.2 ≠ 0 := by
  intro he
  have h : (lineWeb F J).line a₀ x = x := Prod.ext rfl (by simp [lineWeb,foot,he])
  exact hx (mem_union_left _ (mem_image_of_mem _ (mem_image.mpr ⟨x,mem_univ _,h⟩)))

theorem good_line (a₀ a : A) (l : J × Space I K) (w : W)
    (hv : Sum.inr (w,a,l) ∈ (lineWeb F J).vertices W \ badVertices F t J a₀) :
    first l.2 = 0 ∧ t w ≠ height F a l.2 := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
  have hl : l ∈ univ.image ((lineWeb F J).line a) := by
    rcases mem_union.mp hu with h|h
    · obtain ⟨_,_,he⟩ := mem_image.mp h
      cases he
    · obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
      obtain ⟨l',hm,he⟩ := mem_image.mp hb
      cases he
      exact hm
  constructor
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    exact foot_first F _ _
  · intro h
    exact hn (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr
      ⟨l,hl,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ w,h⟩)⟩⟩))

end
end AsymmetricCovering.Geometry
