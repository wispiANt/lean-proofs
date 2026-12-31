module
public import AsymmetricCovering.Web
public import AsymmetricCovering.Regular

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section
variable {A I K J : Type} [DecidableEq I] [Fintype I] [Field K]
variable (F : Frame I A K)

def lineWeb (J : Type) : Web (J × Space I K) A (J × Space I K) where
  line a x := (x.1,foot F a x.2)
  meet := by
    rintro a b hab ⟨u,z⟩ ⟨v,y⟩ ha hb
    exact Prod.ext (show u = v from congrArg Prod.fst ha) (meet F hab (congrArg Prod.snd ha) (congrArg Prod.snd hb))

variable [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem fiber (a : A) (l : J × Space I K) (hl : first l.2 = 0) :
    (univ.filter fun x => (lineWeb F J).line a x = l) =
      univ.image fun t => (l.1,l.2 + ray F a t) := by
  have hf : foot F a l.2 = l.2 := by simp [foot,hl]
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨_,hx⟩
    have he : foot F a x.2 = foot F a l.2 :=
      (show foot F a x.2 = l.2 from congrArg Prod.snd hx).trans hf.symm
    have h1 := congrArg Prod.fst hx.symm
    exact ⟨first x.2 - first l.2,mem_univ _,Prod.ext h1 ((foot_eq F a _ _).mp he).symm⟩
  · rintro ⟨t,_,rfl⟩
    exact ⟨mem_univ _,Prod.ext rfl ((foot_translate F a _ t).trans hf)⟩

theorem fiber_size (a : A) (l : J × Space I K) (hl : first l.2 = 0) :
    (univ.filter fun x => (lineWeb F J).line a x = l).card = Fintype.card K := by
  rw [fiber F a l hl,card_image_of_injective,card_univ]
  intro s t h
  exact ray_inj F a (add_left_cancel (congrArg Prod.snd h))

theorem fiber_le (a : A) (l : J × Space I K) :
    (univ.filter fun x => (lineWeb F J).line a x = l).card ≤ Fintype.card K := by
  by_cases hl : first l.2 = 0
  · exact (fiber_size F a l hl).le
  have hz : (univ.filter fun x => (lineWeb F J).line a x = l) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply hl
    rw [← (mem_filter.mp hx).2]
    exact foot_first F a _
  rw [hz,card_empty]
  exact Nat.zero_le _

theorem lines_count (J : Type) [Fintype J] [DecidableEq J] (a : A) :
    (univ.image ((lineWeb F J).line a)).card * Fintype.card K =
      Fintype.card (J × Space I K) := by
  let f := (lineWeb F J).line a
  let S := univ.image f
  let U := fun m => univ.filter (fun x => f x = m)
  have hd : (↑S : Set (J × Space I K)).PairwiseDisjoint U := by
    intro m _ l _ hml
    exact disjoint_left.mpr fun x ha hb =>
      hml ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hall : S.biUnion U = univ := by
    ext x
    exact iff_of_true (mem_biUnion.mpr ⟨f x,mem_image_of_mem f (mem_univ x),
      mem_filter.mpr ⟨mem_univ x,rfl⟩⟩) (mem_univ x)
  have he (m : J × Space I K) (hm : m ∈ S) : (U m).card = Fintype.card K := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact fiber_size F a _ (foot_first F a _)
  have h := card_biUnion hd
  rw [hall,card_univ,sum_congr rfl he,sum_const,smul_eq_mul] at h
  exact h.symm

end
end AsymmetricCovering.Geometry
