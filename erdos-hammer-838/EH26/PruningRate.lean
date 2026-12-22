module

public import EH26.PruningClock

/-! Total loss for all ordinary instants on the paired clock. -/

@[expose] public section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open EH26.Dense (charge)
open Observe (beginAt block)
open EH25.Opt (cap)
open Cells.Grid (largest logL)
open Param

theorem clock_size (m : Nat) {d : Nat} (hd : 0 < d) :
    2*beginAt d m ≤ (10*m)*cutoff d := by
  have p := cutoff_pos hd
  have t := Nat.mul_le_mul_left m (show Observe.block d ≤ 5*cutoff d from by unfold Observe.block; omega)
  unfold beginAt
  grind

private theorem factor (r D u t d : Nat) :
    r*(D*(d*u^7))*(d*((D+1)*(d*u^7)*t)^2) =
    (r*D*(D+1)^2*u^21*t^2)*d^4 := by
  rw [Nat.mul_pow,Nat.mul_pow _ (d*u^7),Nat.mul_pow d,
    show u^21 = u^7*(u^7)^2 from by rw [← Nat.pow_mul,← Nat.pow_add]]
  grind

private theorem rare_count (D r B : Nat) :
    Eventually fun d => ∀ n ≤ D*cutoff d, r*n*(d*(n*largest B d+1)^2) ≤ d^5 := by
  apply ((subpower B (r*D*(D+1)^2) 21 2).and (grows 1)).map
  intro d e n h
  have t : 0 < largest B d := Nat.pow_pos (by decide)
  have p := Nat.mul_pos (cutoff_pos e.2.1) t
  have u : n*largest B d+1 ≤ (D+1)*cutoff d*largest B d := by
    rw [Nat.succ_mul D,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) p
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left r h)
    (Nat.mul_le_mul_left d (Nat.pow_le_pow_left u 2)))
  rw [cutoff,factor,Nat.pow_succ d 4,Nat.mul_comm (d^4)]
  exact Nat.mul_le_mul_right _ e.1

theorem thin_rate (k m : Nat) {ε : Rat} (he : 0 < ε) :
    Eventually fun d => ∀ S : Band.Source k d, ∀ C K : Nat, ∀ g : Slack.Provider S.F C,
      ∀ v : Nat → Rat, ∀ l : Tape Observe.Trace k d K m, ∀ w : (tagged S g v l).Sample,
      charge (EH26.Dense.Album.paths w) (thin S g v l) ≤ ε := by
  obtain ⟨r,_,pr,h⟩ := EH25.Opt.Log.huge ε 1 he 0
  apply (rare_count (10*m) r (cap k)).map
  intro d ready S C K g v l w
  apply Rat.le_trans (thin_bound S g v l w)
  have hd := Observe.hd S
  have e := Rat.natCast_le_natCast.mpr (ready _ (clock_size m hd))
  rw [Rat.natCast_mul,Rat.natCast_mul r] at e
  have u := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (Nat.pow_pos (n:=5) hd))))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos hd)))] at u
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr pr)
  unfold Noise.Run.rate
  rw [← Rat.mul_assoc,← Rat.mul_assoc]
  exact Rat.le_trans u (by grind)

end EH26.Slack.Slots
