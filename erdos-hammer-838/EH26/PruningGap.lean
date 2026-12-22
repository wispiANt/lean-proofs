module

public import EH26.PruningFee

/-! Cost of a short edge to any fixed right endpoint at the
ordinary posterior, before conditioning on the visible register. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open EH26.Dense (history conditional_total)
open scoped Classical
variable {k d m i K C : Nat} {S : Band.Source k d} {g : Slack.Provider S.F C}
    {v : Nat → Rat} {z : Observe.Trace}

def gap (P : Band.Posterior S.F) (H : Nat) (y x : Point) :=
  decide (x ∈ S.F.bad y H ∧ bounded d H (P.μ x))

theorem gap_bound (P : Band.Posterior S.F) (H : Nat) {y : Point} (hy : y ∈ S.F.pts) :
    P.avg (fun x => flag (gap P H y x)) ≤ ((d^12:Nat):Rat)⁻¹ := by
  let xs := P.xs.filter (gap P H y)
  let b : Rat := ((2^H*d^12:Nat):Rat)
  have h : xs.length ≤ 2^H := by
    apply Nat.le_trans _ (S.F.bad_length y hy H)
    apply Geo.cover ((S.F.valid.sub P.sub).order.nd.filter _)
    intro x hx
    exact (of_decide_eq_true (List.mem_filter.mp hx).2).1
  have t := total_le xs (fun x => b*P.μ x) (fun _ => 1) (fun x hx =>
    (of_decide_eq_true (show gap P H y x from (List.mem_filter.mp hx).2)).2)
  rw [total_mul,total_const,Rat.mul_one] at t
  have eq : P.avg (fun x => flag (gap P H y x)) = total xs P.μ := by
    rw [Band.Posterior.avg,conditional_total]
    apply total_eq
    intro x _
    simp only [flag]
    split <;> simp
  have w := Rat.le_trans t (Rat.natCast_le_natCast.mpr h)
  unfold b at w
  rw [Rat.natCast_mul,Rat.mul_assoc] at w
  rw [eq]
  have p := Rat.natCast_pos.mpr (Nat.pow_pos (n:=12) (Observe.hd S))
  apply Rat.le_of_mul_le_mul_left _ p
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (show 0 < 2^H from Nat.pow_pos (by decide)))
  rw [Rat.mul_one]
  exact w

def strike (S : Band.Source k d) (g : Slack.Provider S.F C) (v : Nat → Rat)
    (i H : Nat) (y : Point) (x : Observe.Trace) :=
  gap (S:=S) (path S g v x (i/S.F.q)).1 H y x.2

theorem ordinary_bound {l : Tape Observe.Trace k d K m} (hi : i ∈ (tagged S g v l).times)
    (H : Nat) {y : Point} (hy : y ∈ S.F.pts) (hx : Occurs (tagged S g v l).L z) :
    history (tagged S g v l) i z (fun x => flag (strike S g v i H y x)) ≤
    history (tagged S g v l) i z (fun _ => 1)*((d^12:Nat):Rat)⁻¹ := by
  let M₀ := M S g v
  let n := 2*Observe.beginAt d m
  let s := initial S.F
  let L := M₀.run s n
  let P := (M₀.atTime s z (i/S.F.q)).1
  let f := Observe.Machine.cylinder (z.1.take (i/S.F.q))
  have u := M₀.conditioned s n (i:=i) ((calendar S.F m).bound i hi) hx
    (fun b x => flag (gap (S:=S) b.1 H y x))
  have a := M₀.conditioned s n (i:=i) ((calendar S.F m).bound i hi) hx (fun _ _ => 1)
  have e : history (tagged S g v l) i z (fun _ => 1) = L.mean f := by
    rw [Band.Posterior.const,Rat.mul_one] at a
    exact a
  have q : 0 < L.mean f := e ▸ EH26.Dense.history_pos i hx
  rw [e]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (gap_bound (S:=S) P H hy) (Rat.le_of_lt q))
  change history (tagged S g v l) i z (fun x => flag (strike S g v i H y x)) =
    L.mean f * P.avg (fun x => flag (gap (S:=S) P H y x)) at u
  rw [u]; exact Rat.le_refl

end EH26.Slack.Slots
