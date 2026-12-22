module

public import EH26.PruningTarget

/-! The total inverse side gain pays for the three ordinary instants
between the exit question and the only possible active split. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open Observe (beginAt)
open scoped Classical
variable {k d m a l C : Nat} {S : Band.Source k d} {g : Slack.Provider S.F C}
    {v : Nat → Rat} {z : Observe.Trace}

private theorem unit_product (js : List Nat) (f : Nat → Rat)
    (h : ∀ j ∈ js, 0 < f j ∧ f j ≤ 1) : 0 < prod js f ∧ prod js f ≤ 1 := by
  induction js with
  | nil => exact ⟨show (0:Rat) < 1 by decide,Rat.le_refl⟩
  | cons j js ih =>
    obtain ⟨p,b⟩ := h j List.mem_cons_self
    obtain ⟨q,c⟩ := ih (fun u hu => h u (List.mem_cons_of_mem j hu))
    have e := mul_le b c (Rat.le_of_lt q) (show (0:Rat) ≤ 1 by decide)
    rw [Rat.one_mul] at e
    exact ⟨Rat.mul_pos p q,e⟩

def debit (S : Band.Source k d) (g : Slack.Provider S.F C)
    (v : Nat → Rat) (z : Observe.Trace) := Ledger.U (M S g v) (initial S.F) z

theorem three (h : Occurs (law S g v m) z) {u} (hu : u+3 ≤ 2*beginAt d m) :
    debit S g v z ≤ tax S g v z u * (tax S g v z (u+1) * tax S g v z (u+2)) := by
  let f := tax S g v z
  let n := 2*beginAt d m
  let j := List.range' (u+3) (n-(u+3))
  let a := List.range u
  let b := List.range' u 3
  have e : List.range n = a ++ b ++ j := by
    unfold a b j
    rw [List.range_eq_range',List.range_eq_range',Nat.add_zero,
      show u = 0+u by omega] <;> simp only [Nat.zero_add]
    have t := List.range'_append_1 (s:=0) (m:=u) (n:=3)
    have r := List.range'_append_1 (s:=0) (m:=u+3) (n:=n-(u+3))
    rw [Nat.zero_add] at t r
    rw [Nat.add_sub_of_le hu] at r
    rw [t,r]
  have w (xs : List Nat) (sub : xs ⊆ a ++ b ++ j) :=
    unit_product xs f (fun i hi => And.intro (charged h
      (List.mem_range.mp (show i ∈ List.range n from e.symm ▸ sub hi))).1
      (charged h (List.mem_range.mp (show i ∈ List.range n from e.symm ▸ sub hi))).2.1)
  obtain ⟨pa,ua⟩ := w a (by simp)
  obtain ⟨pb,ub⟩ := w b (by simp)
  obtain ⟨pj,uj⟩ := w j (by simp)
  have x := Rat.mul_le_mul_of_nonneg_right ua (Rat.le_of_lt pb)
  have y := Rat.mul_le_mul_of_nonneg_left uj (Rat.le_of_lt (Rat.mul_pos pa pb))
  rw [Rat.one_mul] at x
  rw [Rat.mul_one] at y
  have r : debit S g v z = prod (List.range n) f := by
    rw [debit,Ledger.U,Ledger.formula,(Observe.Machine.valid _ h).1]
    rfl
  rw [r,e,prod_append,prod_append]
  have q : prod b f = f u*(f (u+1)*f (u+2)) := by
    simp only [b,List.range',prod,Rat.mul_one]
  exact Rat.le_trans y (q ▸ x)

def tick (d a l : Nat) := 2*(beginAt d a+2*l)+3

theorem pre_paid (h : Occurs (law S g v m) z) (ha : a < m) (hl : l ≤ Param.cutoff d)
    (q : post S g v z (2*(beginAt d a+2*l)) < v (a+1)) :
    post S g v z (tick d a l)*debit S g v z ≤ v (a+1) := by
  let b := beginAt d a+2*l
  let u := 2*b
  have bound := Observe.Clock.advance (d:=d) ha
  unfold Observe.block at bound
  have r : u+3 ≤ 2*beginAt d m := by unfold u b; omega
  have a₀ := (charged h (i:=u) (by omega)).2.2.1
  have a₁ := (charged h (i:=u+1) (by omega)).2.2.1
  have a₂ := (charged h (i:=u+2) (by omega)).2.2.1
  rw [even h (by unfold b; omega),Rat.mul_one] at a₀
  rw [padding h (by omega) (ask h ha hl),Rat.mul_one] at a₁
  have p : width S g v z (u+2) = 1 := by
    rw [show u+2 = 2*(b+1) by unfold u; omega]
    exact even h (by unfold b; omega)
  rw [p,Rat.mul_one] at a₂
  have pos : 0 < post S g v z (u+3) :=
    Band.Posterior.pos _ _ ((M S g v).label h (u+3))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (three h r) (Rat.le_of_lt pos))
  apply Rat.le_trans _ (Rat.le_of_lt q)
  change _ ≤ post S g v z u
  rw [← a₀,← a₁,← a₂]
  grind

end EH26.Slack.Slots
