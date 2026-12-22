module

public import EH26.Recipe52

/-! Strict dominance is an observable test on the selected
report. Skip the nonzero polynomial marks before reading the stored
coefficient and local values. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Dominance53
open Std Lean.Grind Linear Cert50
variable {G B : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

def shift (n : Nat) (p : Row) := List.replicate n (0:Int) ++ p

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem skip (xs ys : List G) (p : Row) :
    dot (shift xs.length p) (xs ++ ys) = dot p ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,shift,List.replicate_succ,List.cons_append,dot,
      IntModule.zero_zsmul,AddCommMonoid.zero_add]
    exact ih

def below (p q : Row) (r : Report B) :=
  r.linear (shift (r.signs.filter (· != .zero)).length (sum p (times (-1) q)))

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem count (ms : Marks G) :
    ((ms.map Prod.fst).filter (· != .zero)).length = (nonzero ms).length := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk s g => cases s <;> simp [Cert50.nonzero] at * <;> exact ih

theorem below_iff (p q : Row) (s : Slate B G) :
    below p q s.report ↔
      dot p (s.common ++ s.sites.flatMap Prod.snd) < dot q (s.common ++ s.sites.flatMap Prod.snd) := by
  simp only [below,Slate.report,cone,count,List.append_assoc,skip,dot_sum,dot_neg]
  grind

structure Race where
  top : Row
  others : List Row

def Race.check (r : Race) (s : Report B) := ∀ p ∈ r.others, below p r.top s

theorem check_iff (r : Race) (s : Slate B G) :
    r.check s.report ↔ ∀ p ∈ r.others,
      dot p (s.common ++ s.sites.flatMap Prod.snd) < dot r.top (s.common ++ s.sites.flatMap Prod.snd) := by
  simp only [Race.check,below_iff]

end EH26.Frame.Dominance53
