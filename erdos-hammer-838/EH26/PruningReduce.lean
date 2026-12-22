module

public import EH26.PruningEdges

/-! The only remaining test is the passive predicate. The passive
estimate may allow a further exceptional set of ordinary paths. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Blueprint
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Slack.Slots
open scoped Classical
variable {k d C G Z i a : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (V : Blueprint S G hz) (g : Slack.Provider S.F C)
    (p : 0 < ρ) (w : (V.pairedRun g).Sample) (extra : Grid Observe.Trace → Bool)

def passiveLoss :=
  charge (Album.paths w) extra +
    charge (Layout.trees w) ((V.pairedLayout g).varies w (V.guard g extra) p)

theorem reduce_loss {ε : Rat}
    (a : charge (Album.paths w)
      (thin S g (Clock.threshold S hz) V.pairedTape) ≤ ε)
    (b : charge (Album.paths w) (fun x => costly S g (Clock.threshold S hz) x.1.1) ≤ ε)
    (c : lineRate k ((k-1)*Z) d ρ ≤ ε)
    (e : charge (Layout.trees w) ((V.pairedLayout g).deficit w (V.guard g extra) p) ≤ ε) :
    V.pairedLoss g p w (V.guard g extra) ≤ V.passiveLoss g p w extra + 4*ε := by
  let L := V.pairedLayout g
  let h := V.guard g extra
  have r := V.pairedLines g p w h (fun _ ok => V.usual g extra ok)
  have s := union (Layout.trees w) (L.line w h p) (L.varies w h p)
  have t := union (Layout.trees w) (fun x => L.line w h p x || L.varies w h p x)
    (L.deficit w h p)
  have u := union (Album.paths w) (thin S g (Clock.threshold S hz) V.pairedTape)
    (fun x => costly S g (Clock.threshold S hz) x.1.1)
  have v := union (Album.paths w) (fun x => thin S g (Clock.threshold S hz) V.pairedTape x ||
    costly S g (Clock.threshold S hz) x.1.1) extra
  have y : charge (Album.paths w) h ≤ 2*ε + charge (Album.paths w) extra := by
    apply Rat.le_trans v
    grind
  unfold pairedLoss passiveLoss Layout.reject
  unfold h L at *
  grind

theorem paired_reduced (hk : 8 ≤ k) (hz : 0 < Z) (p : 0 < ρ) (C : Nat) {ε : Rat} (he : 0 < ε) :
    Param.Eventually fun d => ∀ S : Band.Source k d, ∀ G : Nat,
      ∀ r : Slack.RealPlans S.F C, let g := Slack.provider r ((k-1)*Z)
      ∀ V : Blueprint S G hz, ∀ w : (V.pairedRun g).Sample, ∀ extra,
        V.passiveLoss g p w extra ≤ ε/5 → V.pairedLoss g p w (V.guard g extra) ≤ ε := by
  let m := (k-1)*Z
  have h := Param.quotient_pos he (by decide : (0:Rat) < 5)
  apply (((((thin_rate k m h).and (fee_rate hk m (Slack.budget k C m) h)).and
    (decay k m p h)).and (edge_rate hk hz p h)).and (Noise.Twin.both k m)).map
  intro d u S G r g V w extra l
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,q⟩ := u
  let v := Clock.threshold S hz
  have side := (q S _ g v (Nat.le_add_left ..)).1
  apply Rat.le_trans (V.reduce_loss g p w extra (a S _ _ g v V.pairedTape w)
    (b S _ g v V.pairedTape w side) c (e S _ _ V g w extra))
  have : ε/5*5 = ε := Rat.div_mul_cancel (by decide)
  grind

end EH26.Dense.Blueprint
