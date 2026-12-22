module

public import EH26.LawsByBand
public import EH26.LawsCalibrate

/-! Ordinary dense charges agree with actual single-band probabilities.
The only required calibration is on the ordinary local kernel. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat} (s : Source X k d) (w : s.Sample)
  {D : Nat → X → Rat}

theorem old_price (c : s.Calibrated D) {i : Nat} (hi : i ∈ s.times)
    {x : Path X} (hx : x ∈ w.xs) :
    before w.xs (s.event w none i) x = D i x.1 := by
  have p := w.support x hx
  have e := c i hi _ p.1 _ (p.2 i hi)
  have sub : [i].Sublist s.times := by simpa using hi
  let f := (s.event w none i).base
  let g := (s.event w none i).cell
  have b := w.cylinder s.nd sub (s.hist i) f x
    (fun y hy => by simp only [f,s.base_eq w hy hx,Same,List.map_cons,List.map_nil,
      List.cons.injEq,and_true])
  have a := w.cylinder s.nd sub (pair (s.hist i) (s.cell i)) (pair f g) x
    (fun y hy => by
      simp only [pair,Prod.mk.injEq,f,s.base_eq w hy hx,Same,List.map_cons,List.map_nil,
        List.cons.injEq,and_true]
      change (_ ∧ s.cell i y.1 = s.cell i x.1) ↔ _
      grind)
  simp only [Census.mass,prod,Rat.mul_one,pair,Prod.mk.injEq] at a b
  change prob w.xs f g x (g x) = _
  have h := freq_p w.xs f x hx
  apply mul_cancel_p _ h
  rw [prob,Rat.div_mul_cancel (Rat.ne_of_gt h)]
  rw [a,b,e]
  grind

theorem old_product (c : s.Calibrated D) {a : Nat} (ha : a ∈ s.slots)
    {x : Path X} (hx : x ∈ w.xs) :
    (s.ledger w).old a x = prod (s.inst a) (fun i => D i x.1) := by
  change prod ((s.inst a).map (s.event w none)) _ = _
  rw [prod_map]
  exact prod_eq _ _ _ (fun _ hi => s.old_price w c (s.instant ha hi) hx)

def bandPrice (D : Nat → X → Rat) (j : Nat) (x : X) :=
  prod s.times (fun i => if s.band i = j then D i x else 1)

theorem old_band (c : s.Calibrated D) {j : Nat} (hj : j < s.F.q)
    {x : Path X} (hx : x ∈ w.xs) :
    odds (s.fixedTests w j) w.xs w.pos x = s.bandPrice D j x.1 := by
  rw [s.fixed_odds w hj hx]
  apply prod_eq
  intro i hi
  rw [factor,← s.cell_old w hi hx,s.old_price w c hi hx]

theorem range (c : s.Calibrated D) {i : Nat} (hi : i ∈ s.times)
    {x : Path X} (hx : x ∈ w.xs) : 0 < D i x.1 ∧ D i x.1 ≤ 1 := by
  rw [← s.old_price w c hi hx]
  exact ⟨prob_p _ _ _ _ hx,prob_unit _ _ _ _ hx⟩

end EH26.Laws.Source
