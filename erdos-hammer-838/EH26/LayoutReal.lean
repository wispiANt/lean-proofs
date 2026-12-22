module

public import EH26.LayoutAssignment

/-! Actual marked real layouts on every grid and label windows carrying their own tight path law. No density or atom assumptions are needed. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {k d t i : Nat} {F : Frame k d}

theorem factor {X Y : Type} (xs : List X) (f : X → Y) (g : X → R)
    (e : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → g x = g y) :
    ∃ h : Y → R, ∀ x ∈ xs, h (f x) = g x := by
  refine ⟨fun y => if H : ∃ x ∈ xs, f x = y then g H.choose else 0,?_⟩
  intro x hx
  have H : ∃ z ∈ xs, f z = f x := ⟨x,hx,rfl⟩
  dsimp only
  rw [dif_pos H]
  exact e _ H.choose_spec.1 _ hx H.choose_spec.2

theorem labels (P : Posterior F) (ht : 0 < t) (i : Nat) :
    Nonempty (Assignment P (P.Separated t i)) :=
  assign P ⟨(F.valid.sub P.sub).order,fun _ _ _ _ e => e.1.1,
    fun _ hx _ hy _ hz => P.separated_trans ht hx hy hz⟩

theorem cell_assignment (P : Posterior F) (ht : 0 < t) (i : Nat) :
    Nonempty (Assignment P (P.Cross t i)) :=
  assign P ⟨(F.valid.sub P.sub).order,fun _ hx _ hy e => (P.lift ht hx hy e).1.1,
    fun _ _ _ _ _ _ a b => ⟨Nat.lt_trans a.1 b.1,Nat.lt_trans b.2 a.2⟩⟩

theorem layout (P : Posterior F) (ht : 0 < t) (hi : i < F.q) : Nonempty (Layout P t i) := by
  obtain ⟨S⟩ := cell_assignment P ht i
  obtain ⟨lo,a⟩ := factor P.xs (P.square t i) S.W.l (fun x hx y hy e =>
    S.W.canonical _ hx _ hy (fun _ _ => by unfold Posterior.Cross; rw [e]))
  obtain ⟨up,b⟩ := factor P.xs (P.square t i) S.W.h (fun x hx y hy e =>
    S.same_end hx hy (fun _ _ => by unfold Posterior.Cross; rw [e]))
  obtain ⟨l,h,w,v⟩ := partition S.ids S.nd S.q 0
  rw [S.normal,show (0:R) + 1 = 1 by grind] at w
  refine ⟨⟨ht,hi,S.ids,l,h,?_,w,S.path,S.legal,fun j hj => List.pairwise_map.mpr (S.order j hj),
    lo,up,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    have := S.pos j hj
    have := v j hj
    grind
  · intro j hj
    exact tile_congr _ (S.tight _ hj) (fun _ m => a _ (S.legal _ hj m))
      (fun _ m => b _ (S.legal _ hj m))
  · intro x hx
    rw [a x hx,b x hx]
    exact S.W.positive x hx
  · intro x hx
    rw [a x hx]
    exact S.W.lower x hx
  · intro x hx
    rw [b x hx]
    exact S.W.upper x hx
  · intro x hx y hy e
    rw [b x hx,a y hy]
    exact S.W.apart x hx y hy e
  · intro x hx y hy e
    rw [a x hx,a y hy]
    exact S.W.canonical x hx y hy e
  · intro x hx
    rw [b x hx,a x hx,← S.balance _ hx]
    congr 1
    exact seq_sum _ _ _ fun j hj => by rw [v _ hj]

end EH26.Slack.Construction
