module

public import EH26.PruningActive

/-! Pay once on paths whose combined side gain consumes the entire
dyadic slack. The estimate uses the actual paired meter. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open Observe (beginAt)
open EH25.Opt (cap)
open Cells.Grid (logL)
open Extract (eta)
open scoped Classical
variable {k d m a i K C : Nat} {S : Band.Source k d} {g : Slack.Provider S.F C}
    {v : Nat → Rat} {z : Observe.Trace}

def costly (S : Band.Source k d) (g : Slack.Provider S.F C)
    (v : Nat → Rat) (z : Observe.Trace) :=
  decide (¬ (Observe.Potential.level (debit S g v z):Rat) + 12*logL d + 2 ≤ eta k*d)

theorem meter (side : SideBudget S g v m) :
    eta k*d * Dense.charge (law S g v m) (costly S g v) ≤
      10*Param.gain (cap k) (C+2) S.F.q d + 2 + (12*(logL d:Rat)+3) := by
  let L := law S g v m
  let f (x : Observe.Trace) := Ledger.g (M S g v) (initial S.F) x
  have u : eta k*d * Dense.charge L (costly S g v) ≤
      L.mean (fun x => (f x:Rat) + (12*(logL d:Rat)+3)) := by
    rw [Dense.charge,← Law.scale]
    apply mono
    intro x _
    have a : Observe.Potential.level (debit S g v x) ≤ f x + 1 := by
      unfold f Ledger.g Observe.Potential.bits debit
      omega
    have b := Rat.natCast_le_natCast.mpr a
    rw [Rat.natCast_add,Rat.natCast_ofNat] at b
    rw [flag,costly]
    have := Rat.natCast_nonneg (a:=f x)
    have := Rat.natCast_nonneg (a:=logL d)
    split <;> grind
  rw [L.add,L.constant] at u
  exact Rat.le_trans u (by
    have q : L.mean (fun x => (f x:Rat)) ≤ _ := gain_bound S g v m side
    grind)

theorem fee_rate (hk : 8 ≤ k) (m C : Nat) {ε : Rat} (he : 0 < ε) :
    Param.Eventually fun d => ∀ S : Band.Source k d, ∀ K : Nat, ∀ g : Slack.Provider S.F C,
      ∀ v : Nat → Rat, ∀ l : Tape Observe.Trace k d K m, ∀ w : (tagged S g v l).Sample,
      SideBudget S g v m →
      Dense.charge (Dense.Album.paths w) (fun x => costly S g v x.1.1) ≤ ε := by
  have sm : Param.Sublinear (fun d => 10*Param.allowance (cap k) (C+2) d + 2 +
      (12*(logL d:Rat)+3)) := by
    open Param.Sublinear in
      simpa only [Rat.natCast_ofNat] using
        ((((Param.allowance_small (cap k) (C+2)).scale 10).add (constant 2)).add
          ((logarithm.scale 12).add (constant 3)))
  apply ((Param.grid_ready (cap k)).and (sm.small (Rat.mul_pos (Extract.eta_pos hk) he))).map
  intro d e S K g v l w side
  have q : S.F.q ≤ d := by
    have h := S.F.small
    have r : S.F.q*2 ≤ S.F.q*EH25.Opt.mBase k*EH25.Opt.mBase k := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (show 2 ≤ EH25.Opt.mBase k by unfold EH25.Opt.mBase; omega)
        (Nat.le_mul_of_pos_right _ (by unfold EH25.Opt.mBase; omega))
    omega
  have b := Param.gain_bound (cap k) (C+2) e.1.1 q e.1.2
  rw [Dense.charge,Dense.marginal w (fun z => flag (costly S g v z))]
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Extract.eta_pos hk) (Rat.natCast_pos.mpr e.1.1))
  apply Rat.le_trans (meter side)
  have := e.2
  grind

def bounded (d H : Nat) (p : Rat) := ((2^H*d^12:Nat):Rat)*p ≤ 1

theorem affordable {Z : Nat} (hk : 8 ≤ k) (hz : 0 < Z) (ha : a < (k-1)*Z)
    (h : Occurs (law S g (Clock.threshold S hz) m) z)
    (ok : costly S g (Clock.threshold S hz) z = false)
    (pre : post S g (Clock.threshold S hz) z i*debit S g (Clock.threshold S hz) z ≤
      Clock.threshold S hz (a+1)) :
    bounded d (cut k d ((Dense.schedule k Z hz).level a))
      (post S g (Clock.threshold S hz) z i) := by
  let U := debit S g (Clock.threshold S hz) z
  let n := Observe.Potential.level U
  let r := (Clock.target S hz (a+1)).floor.toNat
  let H := cut k d ((Dense.schedule k Z hz).level a)
  let p := post S g (Clock.threshold S hz) z i
  have pos : 0 < p := Band.Posterior.pos _ _ ((M S g _).label h i)
  have small : H+n+logL d*12 ≤ r :=
    margin S hk hz ha (Classical.byContradiction (of_decide_eq_false ok))
  have pow : d ≤ 2^logL d := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold logL; omega))
  have e : (2^H*d^12)*2^n ≤ 2^r := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) small)
    rw [Nat.pow_add,Nat.pow_add, Nat.pow_mul]
    rw [Nat.mul_right_comm (2^H)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pow _)
  have f : 1 ≤ ((2^n:Nat):Rat)*U := by
    rw [Rat.natCast_pow,Rat.natCast_ofNat]
    exact (Observe.Potential.crossing (Ledger.range _ h).1).1
  have a₁ := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt pos)
  rw [Clock.threshold,if_neg (Nat.succ_ne_zero _)] at pre
  have a₂ : p*U ≤ Clock.dy r := pre
  have a₃ := Rat.mul_le_mul_of_nonneg_left a₂ (Rat.natCast_nonneg (a:=2^n))
  have v : 0 ≤ Clock.dy r := Rat.le_of_lt (Rat.pow_pos (by decide +kernel : (0:Rat)<1/2))
  have a₄ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr e) v
  rw [Rat.natCast_mul,Rat.mul_comm ((2^r:Nat):Rat) (Clock.dy r),Clock.dy_eq] at a₄
  have a₅ := Rat.mul_le_mul_of_nonneg_left
    (show p ≤ ((2^n:Nat):Rat)*Clock.dy r by grind) (Rat.natCast_nonneg (a:=2^H*d^12))
  change ((2^H*d^12:Nat):Rat)*p ≤ 1
  grind

end EH26.Slack.Slots
