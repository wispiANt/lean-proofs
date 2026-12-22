module

public import EH26.PruningGuard

/-! Sum over all candidate split rows. The direct sibling estimate
costs one reciprocal retained mass, with no old-tree comparison. -/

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

def rowPrice (k d : Nat) (ρ : Rat) :=
  (cap k:Rat)*(((d^5:Nat):Rat)*((d^12:Nat):Rat)⁻¹)/ρ

theorem per_row (hi : i ∈ (V.pairedRun g).times) :
    charge (Layout.trees w) (V.event g p w extra i) ≤ rowPrice k d ρ := by
  let s := V.pairedRun g
  have e : Early.End s i := Early.end_of_mem (s:=s) (all_times S.F ((k-1)*Z)) hi
  have n : 0 ≤ ((d^12:Nat):Rat)⁻¹ := Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (Observe.hd S))))
  apply Early.existence_bound w (V.prune g p w extra) (risk S hz g i) (Early.pre s w i) p
    (fun _ ht _ _ hx er => (V.prune g p w extra).retained_mass ht hx er)
  apply Early.exterior_bound w (V.prune g p w extra) (risk S hz g i) (Early.pre s w i) (Rat.mul_nonneg Rat.natCast_nonneg n) (Early.part w e)
  intro y hy x hx
  have u := s.legal _ (w.support _ ((s.mixed w).valid _ hy).1).1
  exact Early.fixed_right w (V.prune g p w extra) (risk S hz g i) e (fun _ h => (V.screened g p w extra h).1 _ hi) n
    (fun _ hz' => ordinary_bound (S:=S) (g:=g) (v:=Clock.threshold S hz) (l:=V.pairedTape) hi (amount S hz i) u hz') x hx

theorem deficit_bound (hk : 8 ≤ k) :
    charge (Layout.trees w) ((V.pairedLayout g).deficit w (V.guard g extra) p) ≤
      (((V.pairedRun g).times.length:Nat):Rat)*rowPrice k d ρ := by
  rw [charge,← total_const]
  exact union_mean _ _ _ _ (fun _ ht => V.witness g p w extra hk ht) _
    (fun _ hi => V.per_row g p w extra hi)

theorem edge_rate (hk : 8 ≤ k) (hz : 0 < Z) (p : 0 < ρ) {ε : Rat} (he : 0 < ε) :
    Param.Eventually fun d => ∀ S : Band.Source k d, ∀ G C : Nat, ∀ V : Blueprint S G hz,
      ∀ g : Slack.Provider S.F C, ∀ w : (V.pairedRun g).Sample, ∀ extra,
        charge (Layout.trees w) ((V.pairedLayout g).deficit w (V.guard g extra) p) ≤ ε := by
  obtain ⟨r,_,_,h⟩ := EH25.Opt.Log.huge (ε*ρ) (cap k) (Rat.mul_pos he p) 1
  apply ((Param.padded (10*((k-1)*Z))).and (Param.grows r)).map
  intro d ready S G C V g w extra
  have hd := Observe.hd S
  have t : (V.pairedRun g).times.length ≤ d^3 := by
    change ((List.range ((k-1)*Z)).map (inst S.F)).flatten.length ≤ _
    rw [all_times,List.length_range,Nat.pow_succ d 2]
    exact Nat.mul_le_mul (Nat.le_trans (clock_size _ hd) ready.1) (Param.source_bounds S).2
  have a : (V.pairedRun g).times.length*d^5*r ≤ d^12 := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ t) ready.2.1)
    rw [← Nat.pow_add,← Nat.pow_succ]
    exact Nat.pow_le_pow_right hd (by decide)
  have y := Rat.natCast_le_natCast.mpr a
  rw [Rat.natCast_mul,Rat.natCast_mul] at y
  have z := Rat.mul_le_mul_of_nonneg_right y (Rat.le_of_lt (Rat.mul_pos he p))
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=(V.pairedRun g).times.length))
       (Rat.natCast_nonneg (a:=d^5)))
  apply Rat.le_trans (V.deficit_bound g p w extra hk)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [rowPrice,Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have q := Rat.natCast_pos.mpr (Nat.pow_pos (n:=12) hd)
  apply Rat.le_of_mul_le_mul_right _ q
  rw [Rat.mul_assoc,Rat.mul_assoc (cap k:Rat),Rat.mul_assoc ((d^5:Nat):Rat),
    Rat.inv_mul_cancel _ (Rat.ne_of_gt q)]
  grind

end EH26.Dense.Blueprint
