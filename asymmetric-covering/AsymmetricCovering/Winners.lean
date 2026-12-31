module
public import AsymmetricCovering.Web

/-! Extract the winning target and line owners from one offer history. -/
@[expose] public section
namespace AsymmetricCovering.Web
open Finset
noncomputable section
variable {X W A L B U : Type} {p : ℕ}

def targetOf : Option (Edge X W p) → Option W
  | some (.inl (_,w)) => some w
  | _ => none

def ownerOf (defaultPt : X) : Option (Edge X W p) → X
  | some (.inl (x,_)) => x
  | _ => defaultPt

variable [Fintype A] [DecidableEq A] [DecidableEq X] [DecidableEq W] [DecidableEq L]
    (G : Web X A L)
    (o : Offers (Edge X W p) (Vertex X A L W) B U)
    (t : B → U) (es : List (Edge X W p))
    (hv : o.vertices = G.tile)

include hv in
theorem won (x : X) (w : W)
    (h : targetOf (o.run t es (.inl x)) = some w) :
    o.eligible (.inl (x,w)) t ∧
      ∀ (a : A) (d : X), ownerOf d (o.run t es (.inr (w,a,G.line a x))) = x := by
  cases he : o.run t es (.inl x) with
  | none => simp [he,targetOf] at h
  | some e =>
    rcases e with ⟨y,u⟩|i
    · obtain ⟨_,hel,hm,hu⟩ := o.accepted t es _ _ he
      rw [hv,point] at hm
      subst y
      simp [he,targetOf] at h
      subst u
      refine ⟨hel,fun a d => ?_⟩
      rw [hu _ (by rw [hv,on_line]; exact ⟨rfl,rfl⟩)]
      rfl
    · simp [he,targetOf] at h

include hv in
theorem no_winner (x : X) :
    targetOf (o.run t es (.inl x)) = none ↔ o.run t es (.inl x) = none := by
  cases he : o.run t es (.inl x) with
  | none => simp [targetOf]
  | some e =>
    rcases e with ⟨y,u⟩|i
    · simp [targetOf]
    · have h := (o.accepted t es _ _ he).2.2.1
      simp [hv,tile] at h

end
end AsymmetricCovering.Web
