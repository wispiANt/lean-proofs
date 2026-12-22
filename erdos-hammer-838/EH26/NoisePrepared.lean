module

public import EH26.NoiseClock
public import EH26.NoiseInactive
public import EH26.SlackMachine

/-! Noise for the paired perturbation program. Its preliminary channel
has label-dependent width but no active band. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Prepared
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open EH25.Opt (cap)
open Cells.Grid (largest)
open scoped Classical
variable {X : Type} {k d C i : Nat} {F : Frame k d} {P Q : Posterior F}

def covered : Slack.Action P C → Prop
  | .regular (.split _ _ _ _ c) _ => c.t ≤ largest (cap k) d
  | _ => True

theorem choose (G : Slack.Provider F C) (P : Posterior F) :
    covered (Slack.choose G P) := by
  unfold Slack.choose
  split
  · split
    · split <;> trivial
    trivial
  trivial

abbrev Has (S : Stage P) := Nonempty (Shape S (largest (cap k) d))

theorem carry (P : Posterior F) {S : Stage Q} (h : Has S) : Has (Slack.carry P S) := by
  by_cases e : P = Q
  · subst P; rw [Slack.carry_eq]; exact h
  rw [Slack.carry,dif_neg e]; exact ⟨plain _ _ _⟩

theorem first (A : Slack.Action P C) (h : covered A) : Has A.first := by
  cases A with
  | side _ _ => exact ⟨plain _ _ _⟩
  | regular r _ =>
    cases r with
    | split _ _ _ _ c => exact ⟨Noise.dense c.plan h⟩
    | _ => exact ⟨plain _ _ _⟩
  | dense _ _ T =>
    refine ⟨Noise.inactive T.prep.stage _ (fun _ _ => rfl) ?_⟩
    intro r hr x _
    exact if_neg (Nat.ne_of_lt hr)

theorem second (A : Slack.Action P C) (j : Nat) : Has (A.second j) := by
  cases A with
  | dense _ _ T =>
    rw [Slack.Action.second,Slack.Pair.second]
    split
    · exact carry _ ⟨Noise.dense T.D T.size⟩
    exact ⟨plain _ _ _⟩
  | _ => exact ⟨plain _ _ _⟩

theorem turn (A : Slack.Program F X C) (h : ∀ b, covered (A.action b))
    (s : State F (Slack.Memory F X)) : Has (A.machine.turn s) := by
  rcases s with ⟨P,u,_|⟨b,j⟩⟩
  · exact first _ (h (P,u))
  exact carry P (second (A.action b) j)

def run (A : Slack.Program F X C) (h : ∀ b, covered (A.action b))
    (s : State F X) (n : Nat) (c : Machine.Calendar F n)
    (a : Machine.Labels A.machine (Slack.beginPair s) n c)
    (w : (A.machine.source (Slack.beginPair s) n c a).Sample) :
    Run F (Slack.Memory F X) (largest (cap k) d) :=
  ⟨A.machine,Slack.beginPair s,n,c,a,w,fun b => Classical.choice (turn A h b),A.calibration s n c a⟩

theorem quiet (k D : Nat) :
    Param.Eventually fun d => ∀ S : Source k d, ∀ X : Type, ∀ C : Nat,
      ∀ A : Slack.Program S.F X C, (∀ b, covered (A.action b)) →
      ∀ (s : State S.F X) (n : Nat), n ≤ D*Param.cutoff d →
      ∀ (c : Machine.Calendar S.F n) (a : Machine.Labels A.machine (Slack.beginPair s) n c)
        (w : (A.machine.source (Slack.beginPair s) n c a).Sample),
      0 < Param.sampleSize d ∧ Param.sampleSize d ≤ S.F.q ∧
        (A.machine.source (Slack.beginPair s) n c a).Quiet w
          (A.machine.charge (Slack.beginPair s)) (Param.sampleSize d) := by
  apply (uniform k (cap k) (2*D+6)).map
  intro d ready S X C A h s n small c a w
  apply ready S _ _ (run A h s n c a w) (Nat.le_refl _) (by omega)
  change 2*n ≤ _
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end EH26.Noise.Prepared
