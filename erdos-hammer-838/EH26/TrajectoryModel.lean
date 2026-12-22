module

public import EH26.FrameModel
public import EH26.TrajectoryPattern

/-! One fixed two-step extension for all winning sweep games. It has
the IVT field and the saturated divisible group used by Frame.Linear. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar.Field.Uni
open EH26.Frame.Linear

variable {A F J : Type} [Lean.Grind.Field F] [LT F]
  {s : Schedule A} {T : EndTest A} {c : Index → A}

theorem Profile.limit (U : Ultra J) (v : J → Index → Tape F)
    (h : ∀ t : Task Index, U.large (fun j => Meets c s T (v j) t)) :
    Profile s T c (U.gather v) := by
  constructor
  · intro i
    have q : Increasing [i] := by simp [Increasing]
    exact U.typed s (fun j => v j i)
      (U.mono (h ⟨[i],⟨0,[]⟩⟩) fun _ b => (b q).2.2 i (by simp))
  · intro xs k p m
    have q := U.accept T xs c v (U.mono (h ⟨xs,⟨0,[]⟩⟩) (fun _ t => (t k).2.1))
    have b := q _ (List.Sublist.refl _) p (by rw [List.map_map]; exact m)
    rw [List.map_map] at b
    exact b
  · intro xs k D
    exact U.coherent D s xs c v (U.mono (h ⟨xs,D⟩) (fun _ t => (t k).1))

theorem Profile.diagonal {v : Index → Tape F} (h : Profile s T c v) (U : Ultra J) :
    Profile s T c (U.gather (fun _ => v)) := by
  apply Profile.limit
  intro t
  apply U.all
  intro _ k
  refine ⟨h.coherent _ k _,?_,fun i _ => h.typed i⟩
  intro xs sub p m
  obtain ⟨ys,z,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.map_map] at m ⊢
  exact h.tests ys (List.Pairwise.sublist z k) p m

abbrev Trials := List (Task Index)

def cap (ts : Trials) : Nat := ts.foldr (fun t n => max t.tests.arity n) 0

def Fine (U : Ultra Trials) := ∀ t : Task Index, U.large (fun ts => t ∈ ts)

theorem Fine.tall {U : Ultra Trials} (h : Fine U) : Tall U cap := by
  intro n
  apply U.mono (h ⟨[],⟨n,[]⟩⟩)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.mem_cons,show cap (t::ts) = max t.tests.arity (cap ts) from rfl]
    rintro (rfl|m)
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem Fine.first {U : Ultra Trials} (h : Fine U) (win : Unbounded s R T) (c : Index → A) :
    ∃ v : Index → Tape (U.Power R), Profile s T c v := by
  obtain ⟨v,k⟩ := Classical.axiomOfChoice (simultaneous c win)
  exact ⟨U.gather v,Profile.limit U v (fun t => U.mono (h t) fun ts m => k ts t m)⟩

theorem Fine.criterion {U : Ultra Trials} (h : Fine U) (tests : Checklist T)
    (dense : Index.painted c) :
    Unbounded s R T ↔ ∃ v : Index → Tape (Scalar U), Profile s T c v := by
  constructor
  · intro win
    obtain ⟨_,p⟩ := h.first win c
    exact ⟨_,p.diagonal U⟩
  · rintro ⟨v,p⟩
    exact (all_lengths tests).mpr (p.sound tests dense R.ivt (ivt U))

theorem joint_model :
    ∃ U : Ultra Trials, Fine U ∧ P.IVT (Scalar U) ∧
      Saturated (Gamma U) ∧ Divisible (Gamma U) ∧
      (∀ g : Gamma U, ∃ x, 0 < x ∧ (valuation U).val x = g) ∧
      ∀ {B : Type} (s : Schedule B) {T : EndTest B}, Checklist T →
        ∀ c : Index → B, Index.painted c →
          (Unbounded s R T ↔ ∃ v : Index → Tape (Scalar U), Profile s T c v) := by
  obtain ⟨U,h⟩ := Ultra.fine (Task Index)
  exact ⟨U,h,ivt U,saturated U (Fine.tall h),divisible U,realize_value U,
    by intro B s T tests c dense; exact Fine.criterion h tests dense⟩

end EH26.Trajectory
