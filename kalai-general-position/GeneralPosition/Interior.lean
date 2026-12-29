module

public import GeneralPosition.Append
public import GeneralPosition.Original

@[expose] public section

open Finset
namespace Cascade
noncomputable section
variable {d : ℕ} {X S B A : Finset (Point d)} {x : Point d}

/-- A list with a specified endpoint. The two supports and their union
size are all that is needed for the counting argument. -/
structure Edge (X : Finset (Point d)) (x : Point d) (I S : Finset (Point d)) : Prop where
  sub : I ⊆ X
  size : I.card = d+2
  left : Support x ↑S
  right : ∃ B : Finset (Point d), Support x ↑B ∧ S ∪ B = I

namespace Row
variable (R : Row X x S)

theorem Change.edge {R : Row X x S} (E : R.Change A) :
    Edge X x (S ∪ A) S :=
  ⟨union_subset R.sub (E.sub.trans sdiff_subset),by rw [← E.union,E.union_size],
   R.supp,_,E.valid,E.union⟩

include R in
theorem from_second (hb : Support x ↑B) (hs : B ⊆ X) (hne : S ≠ B) :
    ∃ A ⊆ B \ S, Input x S A := by
  classical
  obtain ⟨w,hp,hw⟩ := hb.weights
  have hproj : ∑ y ∈ B, w y • project x S y = 0 := by
    have he : ∑ y ∈ B, w y • (y-x) = 0 := by
      have hx : ∑ y ∈ B, w y • y = x := by
        simpa [liftPoint,Prod.fst_sum] using congrArg Prod.fst hw
      have ho : ∑ y ∈ B, w y = 1 := by
        simpa [liftPoint,Prod.snd_sum] using congrArg Prod.snd hw
      simp only [smul_sub,sum_sub_distrib,← sum_smul,hx,ho,one_smul,sub_self]
    unfold project
    simpa only [map_sum,map_smul,map_zero] using congrArg (vectorSpan ℝ (S : Set (Point d))).mkQ he
  have hsum : ∑ y ∈ B \ S, w y • project x S y = 0 := by
    refine (sum_subset sdiff_subset ?_).trans hproj
    intro y hy hn
    have hyS : y ∈ S := by by_contra h; exact hn (mem_sdiff.mpr ⟨hy,h⟩)
    have hz : project x S y = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [R.supp.dirs]
      exact Submodule.subset_span ⟨y,hyS,rfl⟩
    rw [hz,smul_zero]
  have hn : ¬ B ⊆ S := by
    intro hsub
    have hh := R.supp.union_large hb R.gp (coe_subset.mpr R.sub) (coe_subset.mpr hs)
      (fun h => hne (coe_injective h))
    rw [← coe_union,union_eq_left.mpr hsub,Set.ncard_coe_finset] at hh
    have := R.size
    omega
  obtain ⟨y,hy,hout⟩ := not_subset.mp hn
  have hu : UniformRow (project x S) (B \ S) := fun D hd =>
    R.uniform D (hd.trans (sdiff_subset_sdiff hs Subset.rfl))
  obtain ⟨A,ha,_,hc⟩ := hu.extract (fun y hy => (hp y (mem_sdiff.mp hy).1).le)
    hsum (mem_sdiff.mpr ⟨hy,hout⟩) (hp y hy)
  exact ⟨A,ha,hc⟩

end Row

namespace Edge
variable {I : Finset (Point d)} (h : Edge X x I S)

include h in
theorem subset : S ⊆ I := by
  obtain ⟨B,_,rfl⟩ := h.right
  exact subset_union_left

include h in
theorem anchor (hg : GeneralPosition X) : Row.Input x S (I \ S) := by
  obtain ⟨B,hb,he⟩ := h.right
  have hs := h.subset.trans h.sub
  let R : Row X x S := ⟨Classical.choice (h.left.chart hg hs),hg,hs,h.left⟩
  have hc : (I \ S).card = rowRank (S : Set (Point d))+1 := by
    rw [card_sdiff_of_subset h.subset,h.size]
    have := R.size
    omega
  have he' : I \ S = B \ S := by rw [← he]; ext; simp
  have hn : S ≠ B := by
    rintro rfl
    simp [he'] at hc
  obtain ⟨A,ha,hi⟩ := R.from_second hb
    ((show B ⊆ I by rw [← he]; exact subset_union_right).trans h.sub) hn
  rw [← he'] at ha
  have heq : A = I \ S := eq_of_subset_of_card_le ha (by rw [hc,hi.1,R.supp.rank])
  exact heq ▸ hi

theorem between (hg : GeneralPosition X) (hs : S ⊆ X) (hb : B ⊆ X)
    (h : Support x ↑S) (h' : Support x ↑B) (hne : S ≠ B) :
    ∃ I ⊆ S ∪ B, Edge X x I S := by
  let R : Row X x S := ⟨Classical.choice (h.chart hg hs),hg,hs,h⟩
  obtain ⟨A,ha,hc⟩ := R.from_second h' hb hne
  obtain ⟨E⟩ := R.change_exists (ha.trans (sdiff_subset_sdiff hb Subset.rfl)) hc
  exact ⟨_,union_subset_union Subset.rfl (ha.trans sdiff_subset),E.edge⟩

end Edge
end
end Cascade
