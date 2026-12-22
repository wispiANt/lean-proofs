module

public import EH26.SlackTax

/-! Two instants per regular or side question. The second instant
is padding unless the dense intervention succeeds. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (loglog)
variable {C : Nat}

inductive Action (P : Posterior F) (C : Nat) where
  | regular (r : Rule P) (h : r.Good C)
  | dense (go : 1 < P.xs.length) (i : Nat) (T : Pair P i C)
  | side (Y : Type) (f : Point → Y)

def choose (G : Provider F C) (P : Posterior F) : Action P C :=
  if g : 1 < P.xs.length then
    if h : Light P then
      if a : ∃ i, Rich P i then .dense g a.choose (G P h _ a.choose_spec)
      else .regular (.scan g h fun i hi => Rat.not_lt.mp fun b =>
        a ⟨i,hi,Rat.le_of_lt b⟩) trivial
    else
      let e : ∃ x ∈ P.xs, limit k d < P.μ x := by
        apply Classical.byContradiction
        intro u
        exact h (fun x hx => Rat.not_lt.mp fun v => u ⟨x,hx,v⟩)
      .regular (.find g e.choose e.choose_spec.1 e.choose_spec.2) trivial
  else .regular (.pad g) trivial

namespace Action

def first : Action P C → Stage P
  | .regular r _ => r.test
  | .dense _ _ T => T.prep.stage
  | .side _ f => Stage.plain P f

def second (A : Action P C) (j : Nat) : Stage (A.first.after j) :=
  match A with
  | .regular r _ => Stage.plain (r.test.after j) (fun _ => ())
  | .dense _ _ T => T.second j
  | .side _ f => Stage.plain ((Stage.plain P f).after j) (fun _ => ())

def count (f : Rule P → Rat) (w : Rat) : Action P C → Rat
  | .regular r _ => f r
  | .dense .. => w
  | .side .. => 0

def sideCost : Action P C → Rat
  | .side _ f => fee (Stage.plain P f)
  | _ => 0

variable (A : Action P C)
def find := A.count Rule.findCost 0
def scan := A.count Rule.scanCost 0
def split := A.count Rule.splitCost 1
def totalCost := A.find + A.split + A.scan

theorem active (G : Provider F C) (P : Posterior F) :
    (choose G P).totalCost = live P := by
  unfold choose
  split
  · rename_i g
    split
    · split
      · simp only [totalCost,find,split,scan,count,live,bit_yes g]; grind
      simp only [totalCost,find,split,scan,count,Rule.total_cost]
    simp only [totalCost,find,split,scan,count,Rule.total_cost]
  simp only [totalCost,find,split,scan,count,Rule.total_cost]

theorem first_ok : Compatible A.first := by
  cases A with
  | regular r _ => exact compatible r.proper
  | dense _ _ T => exact T.prep.valid
  | side _ f => exact compatible (Stage.ordinary _ _)

theorem second_ok (j : Nat) : (A.second j).Proper := by
  cases A with
  | dense _ _ T => exact T.proper j
  | _ => exact Stage.ordinary _ _

theorem find_bound : limit k d * A.find + A.first.law.mean
    (fun j => live (A.first.after j)) ≤ live P := by
  cases A with
  | regular r _ => exact r.find_bound
  | _ => simp only [find,count,Rat.mul_zero,Rat.zero_add]; exact mean_live _

theorem scan_bound : A.scan + 4*Param.slope d * A.first.law.mean
    (fun j => cone (A.first.after j)) ≤ 4*Param.slope d*cone P := by
  cases A with
  | regular r _ => exact r.scan_bound
  | _ =>
    simp only [scan,count,Rat.zero_add]
    exact Rat.mul_le_mul_of_nonneg_left (mean_cone _)
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Param.slope_pos d)))

theorem split_bound : Param.density d * A.split +
    4*A.first.law.mean (fun j => Pair.remain (A.second j)) ≤ 4*energy P := by
  have le : 4*A.first.law.mean (fun j => Pair.remain (A.second j)) ≤
      4*A.first.law.mean (fun j => energy (A.first.after j)) :=
    Rat.mul_le_mul_of_nonneg_left (Registers.mono _ fun _ _ => energy_le _) (by decide)
  cases A with
  | regular r _ =>
    have := r.split_bound
    simp only [first,split,count] at le ⊢
    grind
  | dense _ _ T =>
    rw [split,count,Rat.mul_one]
    exact T.energy_debit
  | side _ f =>
    simp only [split,count,Rat.mul_zero,Rat.zero_add]
    exact Rat.le_trans le (Rat.mul_le_mul_of_nonneg_left (energy_le _) (by decide))

theorem pad_fee (Q : Posterior F) : due (Stage.plain Q (fun _ => ())) ≤
    quality d C * information (Stage.plain Q (fun _ => ())) := by
  rw [empty_due,free_charge,Rat.mul_zero]; exact Rat.le_refl

theorem second_fee (j : Nat) : due (A.second j) ≤ quality d C * information (A.second j) := by
  cases A with
  | dense _ _ T => erw [second,second_due]; exact T.second_fee j
  | regular r _ => exact pad_fee (r.test.after j)
  | side _ f => exact pad_fee ((Stage.plain P f).after j)

def allowance (d : Nat) := Param.density d/(loglog d:Rat)^2

theorem first_fee : due A.first ≤
    2*A.find + 2*(Param.letter F.q:Rat)*A.scan + quality d C*information A.first +
      allowance d*A.split + A.sideCost := by
  cases A with
  | regular r h =>
    have e : due r.test = fee r.test := by
      cases r with
      | split _ _ _ _ c => exact due_eq _ (.inl c.plan.active)
      | _ => exact plain_due _ _
    have nn : 0 ≤ allowance d*r.splitCost := by
      apply Rat.mul_nonneg
      · exact Rat.le_of_lt (div_pos (Param.density_pos d) (Rat.pow_pos (Param.vpos d)))
      cases r <;> simp only [Rule.splitCost] <;> decide
    simp only [first,e,sideCost,Rat.add_zero]
    have := r.fee_bound h
    simp only [find,scan,split,count]
    grind
  | dense _ _ T =>
    have nn : 0 ≤ quality d C*information T.prep.stage := by
      apply Rat.mul_nonneg (quality_nn _ _)
      apply Posterior.nn
      exact fun x hx => Potential.nn (T.prep.stage.C.pos _ hx) (T.prep.stage.C.unit _ hx)
    have e : due T.prep.stage ≤ allowance d := by
      unfold due
      have w (j x) : tax T.prep.stage j x = T.prep.toll j x := by
        rw [tax,if_neg (show ¬ T.prep.stage.active < F.q from Nat.lt_irrefl _)]
        rfl
      simp only [w]
      exact T.toll
    simp only [first,sideCost,find,split,scan,count,Rat.mul_zero,Rat.mul_one]
    grind
  | side _ f =>
    simp only [first,sideCost,find,split,scan,count,plain_due,free_charge,Rat.mul_zero]
    grind

end Action
end EH26.Slack
