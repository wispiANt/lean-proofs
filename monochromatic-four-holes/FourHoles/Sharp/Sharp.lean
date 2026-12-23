module
public import FourHoles.Sharp.Reversal
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {D E : Finset Point} {p : Drawing n}

theorem eitherOrder (cert : CornerExclusion) (lo : Bottom p) (eq : D ∪ E = p.R ∪ p.B)
    (sib : Siblings D E) (ds : 22 ≤ D.card) (es : 22 ≤ E.card)
    (blue : ∀ z ∈ E, Profile D p.R z False) (red : ∀ z ∈ D, Profile E p.R z True) : False := by
  obtain ⟨x⟩ := p.getSpan (H := D) (by rw [←eq]; exact Finset.subset_union_left) (by omega)
  obtain ⟨y⟩ := p.getSpan (H := E) (by rw [←eq]; exact Finset.subset_union_right) (by omega)
  rcases lt_or_gt_of_ne (p.separate eq sib.dis _ x.left _ y.left) with l|l
  · have f := farOrder eq sib lo ds es l
    have eq' : D.image flip ∪ E.image flip = (Mirror.rev p).R ∪ (Mirror.rev p).B := by
      change _ = p.R.image flip ∪ p.B.image flip
      rw [←Finset.image_union,←Finset.image_union,eq]
    apply leftCase (x := Mirror.span x) (y := Mirror.span y) cert (Mirror.bottom p lo) eq'
      (Mirror.siblings sib)
    · rwa [Finset.card_image_of_injective _ Mirror.inj]
    · rwa [Finset.card_image_of_injective _ Mirror.inj]
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact Mirror.profile (blue q hq)
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact Mirror.profile (red q hq)
    · change flip y.hi 0 < flip x.hi 0
      simpa using f
  exact leftCase cert lo eq sib ds es blue red l

theorem ordered (cert : CornerExclusion) : OrderedGoal := by
  intro n p D E lo eq sib ds es
  obtain ⟨t,g,h⟩ := profiles sib eq.symm p.disj p.avoids (by omega) (by omega)
  by_cases u : t
  · rw [propext (iff_true_intro u)] at g h
    rw [show (¬True) = False by simp] at h
    exact eitherOrder cert lo ((Finset.union_comm _ _).trans eq) sib.symm es ds h g
  rw [propext (iff_false_intro u)] at g h
  rw [show (¬False) = True by simp] at h
  exact eitherOrder cert lo eq sib ds es g h

theorem sharp (cert : CornerExclusion) : Upper := orderedUpper (ordered cert)
end FourHoles.CornerGeometry
