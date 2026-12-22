module

public import EH26.LawsAccount

/-! The precise slot identity needed in Registers.Plan. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat}

theorem unique_prod {js : List Nat} (nd : js.Nodup) {j : Nat} (hj : j ∈ js) (a : Rat) :
    prod js (fun i => if j = i then a else 1) = a := by
  induction js with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    rw [prod]
    rcases List.mem_cons.mp hj with rfl|e
    · rw [if_pos rfl,prod_eq _ _ (fun _ => 1)
        (fun y hy => if_neg (by intro p; subst y; contradiction)),prod_const,one_pow,Rat.mul_one]
    · rw [if_neg (by intro p; subst i; contradiction),ih t e,Rat.one_mul]

namespace Source
variable (s : Source X k d) (w : s.Sample)

theorem cell_old {i : Nat} (hi : i ∈ s.times) {x : Path X} (hx : x ∈ w.xs) :
    before w.xs (s.event w none i) x = s.charge w false (one (s.band i)) i x := by
  rw [s.single w false hi hx]
  exact congrFun (equal_prob _ _ _ _ x (fun y _ => by simp [reveal])) _

theorem cell_new {i : Nat} (hi : i ∈ s.times) {x : Path X} (hx : x ∈ w.xs) :
    after w.xs (s.event w none i) x = s.charge w true (one (s.band i)) i x :=
  (s.single w true hi hx).symm

theorem slot {a : Nat} (ha : a ∈ s.slots) {x : Path X} (hx : x ∈ w.xs)
    {j : Nat} (hj : j < s.F.q) :
    odds (s.pre w a ++ s.mid w a) (s.mixed w).ys (s.mixed w).pos (x,j) /
      odds (s.pre w a) (s.mixed w).ys (s.mixed w).pos (x,j) =
    prod (s.inst a) (s.factor w true x j) := by
  obtain ⟨rs,t⟩ := s.divide ha
  have e := (s.fresh w).accumulate (s.earlier a) (s.inst a) rs t _ (s.mixed_mem w hx hj)
  have p := odds_pos (s.pre w a) (s.mixed w).ys (s.mixed w).pos (x,j)
  apply mul_cancel_p _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm (prod _ _)]
  refine e.trans ?_
  exact congrArg (odds (s.pre w a) (s.mixed w).ys (s.mixed w).pos (x,j) * ·)
    (prod_eq _ _ _ (fun i _ => s.script_charge w (s.mixed w) true i (s.mixed_mem w hx hj)))

theorem byBand (x : Path X) (hx : x ∈ (s.ledger w).xs) (a : Nat) (ha : a ∈ (s.ledger w).slots) :
    (s.ledger w).fresh a x = prod (List.range s.F.q) (fun j =>
    odds (s.pre w a ++ s.mid w a) (s.mixed w).ys (s.mixed w).pos (x,j) /
      odds (s.pre w a) (s.mixed w).ys (s.mixed w).pos (x,j)) := by
  rw [prod_eq (List.range s.F.q) _ (fun j => prod (s.inst a) (s.factor w true x j))
    (fun j hj => s.slot w ha hx (List.mem_range.mp hj)),prod_swap]
  change prod ((s.inst a).map (s.event w none)) _ = _
  rw [prod_map]
  apply prod_eq
  intro i hi
  refine (s.cell_new w (s.instant ha hi) hx).trans ?_
  exact (unique_prod List.nodup_range (List.mem_range.mpr
    (s.valid i (s.instant ha hi))) _).symm

end Source
end EH26.Laws
