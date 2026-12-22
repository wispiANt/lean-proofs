module

public import EH26.DenseExceptions

/-! Uniformly negligible marker deletions under the ordinary gain bound.
The coefficient paying for the ordinary clock is independent of the
coefficient used to express the budgets of the pruning tests. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Geo.Words.Game.Marker
open Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
variable {k : Nat}

theorem negligible (hk : 8 ≤ k) (Z C : Nat) {ε : Rat} (hp : 0 < ε) :
    Param.Eventually fun d => ∀ {K G W : Nat} {ρ : Rat} {S : Band.Source k d}
      (o : Ordinary S ρ G Z K W) {P : Type} (A : Album o.s ((k-1)*Z) P),
      o.s.Sample →
      o.s.L.mean (fun x => (o.a.g x:Rat)) ≤ 10*Param.gain (cap k) C o.s.F.q d + 2 →
      o.s.L.mean (fun x => flag (A.residual (posterior o) x)) ≤ (((k-1)*Z:Nat):Rat)*loss d →
      o.s.L.mean (fun x => flag (A.exceptional x)) ≤ ε := by
  have u := Param.quotient_pos hp (by decide : (0:Rat) < 2)
  have v := (Extract.unit_bounds hk).1
  apply (((Param.grid_ready (cap k)).and ((small (cap k) C).small
    (Rat.mul_pos v u))).and (light_limit ((k-1)*Z) u)).map
  intro d e K G W ρ S o P A w fee light
  have a := Param.gain_bound (cap k) C o.hd o.small e.1.1.2
  apply Rat.le_trans (omitted o A w hk (10*Param.allowance (cap k) C d+2) (by grind) light)
  have b : ceiling (cap k) C d / (d*Extract.unit k) ≤ ε/2 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (Rat.natCast_pos.mpr o.hd) v)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr o.hd) v)),
        Rat.mul_comm (ε/2),Rat.mul_assoc]
    exact e.1.2
  have y : ε/2*2 = ε := Rat.div_mul_cancel (by decide)
  unfold ceiling at b
  grind

end EH26.Dense
