module

public import EH26.SlackLight

/-! Simulate packets using the actual prefixes on the paired clock.
Missing recordings are charged separately by the ordinary gain. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Blueprint
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Laws Laws.Source
open Geo.Words.Game Geo.Words.Game.Marker
open EH25.Opt (cap)
variable {k d G Z C : Nat} {hz : 0 < Z} {ρ δ : Rat}
variable {S : Band.Source k d} (V : Blueprint S G hz)

def pairedPlan : Cells.Plan V.U (List Nat) Observe.Trace where
  law := V.law
  bits := Cells.Scale.bits V.U.K (cap k) (Laws.scale V.U.K (cap k) ((k-1)*Z) d)
  enough := Cells.Scale.enough _ _ V.large
  prior := Slack.Slots.prior d
  start := []
  empty x := by simp [Slack.Slots.prior,Observe.beginAt]
  terminal x := terminal S.F G x.2

def pairedTape : Tape Observe.Trace k d V.U.K ((k-1)*Z) :=
  Letters.of_plan V.pairedPlan V.positive rfl

variable (g : Slack.Provider S.F C)

abbrev pairedRun := Slack.Slots.source S g (Laws.Clock.threshold S hz) ((k-1)*Z)
  (Slack.Slots.labels S g _ V.pairedTape)

def pairedLayout : Layout (V.pairedRun g) (List Nat) G hz V.pairedTape where
  A := Slack.Slots.album S g _ _
  U := V.U
  J := V.pairedPlan
  spell := Slack.Slots.spelling S g _ V.pairedTape
  prior := rfl
  out _ := rfl
  naming _ _ _ := rfl

def pairedLoss (p : 0 < ρ) (w : (V.pairedRun g).Sample) (bad : Grid Observe.Trace → Bool) :=
  charge (Album.paths w) bad + charge (Layout.trees w) ((V.pairedLayout g).reject w bad p)

theorem pairedAttempt (hk : 8 ≤ k) (p : 0 < ρ) (hg : 0 < G) (hz : 0 < Z)
    (C : Nat) (small : 0 < δ) :
    Param.Eventually fun d => ∀ S : Band.Source k d, ∀ r : Slack.RealPlans S.F C,
      let g := Slack.provider r ((k-1)*Z)
      ∀ V : Blueprint S G hz, ∀ w : (V.pairedRun g).Sample, ∀ bad,
        V.pairedLoss g p w bad ≤ δ/2 → ∀ m, Slack.Complete S ρ δ G Z V.U.K C m := by
  have hp := Param.quotient_pos small (by decide : (0:Rat) < 2)
  apply (negligible hk Z (Slack.budget k C ((k-1)*Z)+2) hp).map
  intro d e S r g V w bad h m
  refine ⟨r,V.pairedTape,?_⟩
  intro _ _ _ _ fit _ side
  let v := Laws.Clock.threshold S hz
  let L := V.pairedLayout g
  let o := Slack.Slots.ordinary S g V.pairedTape hk hz p hg fit side
  obtain ⟨W,le,a,b⟩ := Joint.bookkeeping (Slack.budget k C ((k-1)*Z)+2)
    (cap k) V.U.K ((k-1)*Z) d S.F.q
    (L.A.tests w bad).budget (charge (Layout.trees w) (L.reject w bad p))
  let y := Slack.raise S o le
  let tests := L.checks w bad p a b
  have clean : ∀ z : y.s.Cohort w, ∀ i, L.Clean i (y.setup w tests z) tests :=
    fun z i => L.accept w bad p tests rfl rfl z i _
  refine ⟨W,le,w,tests,?_,(fun z i => L.decorate i _ tests (clean z i)),
    (fun z i => L.measured i _ tests (clean z i) o.hd m)⟩
  have ex : charge (V.pairedRun g).L L.A.exceptional ≤ δ/2 :=
    e o L.A w o.gain (Slack.Slots.residual_rate S g v (Slack.Slots.labels S g v V.pairedTape))
  have u := L.A.expense w bad
  change (L.A.tests w bad).budget +
    (exactTest (Layout.trees w) (L.reject w bad p)).budget ≤ δ
  rw [exact_budget]
  change charge (Album.paths w) bad + charge (Layout.trees w) (L.reject w bad p) ≤ δ/2 at h
  have j : δ/2*2 = δ := Rat.div_mul_cancel (by decide)
  grind

end EH26.Dense.Blueprint
