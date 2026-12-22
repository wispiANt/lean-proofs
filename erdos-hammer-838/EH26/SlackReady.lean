module

public import EH26.JointPrune
public import EH26.NoiseFinish
public import EH26.NoiseTwinBudget
public import EH26.SlackOrdinary

/-! Side costs and sampling noise on exactly the same paired clock
as the ordinary register law. Uniformity is in the per-frame plans. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open EH25.Opt (cap)
open Laws.Clock (threshold)
variable {C K G Z m W : Nat} {ρ : Rat}

theorem increase {A : Dense P t i} (h : A.Rare C) (le : C ≤ W) : A.Rare W := by
  obtain ⟨n,a⟩ := h
  refine ⟨n,Rat.le_trans a ?_⟩
  have nn : 0 ≤ information (Stage.observe A) :=
    P.nn fun x hx => Potential.nn (A.channel.pos x hx) (A.channel.unit x hx)
  apply Rat.mul_le_mul_of_nonneg_right _ nn
  unfold quality
  simp only [Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Param.vpos d))))

def budget (k C m : Nat) := Param.flagBudget k C + 31*m

def provider (real : RealPlans F C) (m : Nat) : Provider F (budget k C m) :=
  fun P l i h =>
    let T := Classical.choice (supply real) P l i h
    ⟨T.Q,T.z,T.a,T.b,T.prep,T.large,T.t,T.size,T.D,
     increase T.rare (Nat.le_add_right ..),T.debit,T.toll⟩

def raise (S : Band.Source k d) (o : Laws.Ordinary S ρ G Z K C) (le : C ≤ W) :
    Laws.Ordinary S ρ G Z K W where
  X := o.X
  s := o.s
  source := o.source
  hd := o.hd
  hz := o.hz
  small := o.small
  hours := o.hours
  many := o.many
  pos := o.pos
  groups := o.groups
  fit := o.fit
  D := o.D
  calibrated := o.calibrated
  a := o.a
  target := o.target
  gain := by
    have := Joint.gain_mono le (cap k) o.s.F.q d
    have := o.gain
    grind
  tape := o.tape
  spelling := o.spelling

def FinalSteps {S : Band.Source k d} (o : Laws.Ordinary S ρ G Z K C) (δ : Rat) (m : Nat) :=
  ∃ W, ∃ le : C ≤ W, ∃ w : o.s.Sample, ∃ tests : o.s.Checks w K ((k-1)*Z) W,
    tests.path.budget + tests.discard.budget ≤ δ ∧
    ∃ decorate : ∀ z : o.s.Cohort w, ∀ i : o.s.Class w,
      Laws.Source.Cohort.Decoration i ((raise S o le).setup w tests z) o.tape tests,
      ∀ z i, (decorate z i).Fits o.hd o.hz m

theorem close {S : Band.Source k d} {o : Laws.Ordinary S ρ G Z K C} {δ : Rat}
    (quiet : ∀ w : o.s.Sample, 0 < Param.sampleSize d ∧ Param.sampleSize d ≤ o.s.F.q ∧
      o.s.Quiet w o.D (Param.sampleSize d))
    (f : FinalSteps o δ m) :
    ∃ W : Nat, ∃ o' : Laws.Ordinary S ρ G Z K W,
      ∃ w : o'.s.Sample, ∃ a : o'.Finish w m,
        o'.s.L.mean (fun x => (o'.a.g x:Rat)) ≤ 10*Param.gain (cap k) C o'.s.F.q d + 2 ∧
        a.tests.path.budget + a.tests.discard.budget ≤ δ := by
  obtain ⟨W,h,w,b,l,u,v⟩ := f
  exact ⟨W,raise S o h,w,Noise.finish (o:=raise S o h) (quiet w) b u v,o.gain,l⟩

end EH26.Slack
