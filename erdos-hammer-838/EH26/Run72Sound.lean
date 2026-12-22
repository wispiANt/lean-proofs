module

public import EH26.Run72

/-! Recover public play from any accepted mixture of ordinary answers
and answers preceded by a private deterministic sweep. -/

@[expose] public section
namespace EH26.Frame.Run72
open Std Trajectory Cert50 Cert64 Run70 Wire72 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 4500000
variable {a : Nat} {A : Type} (O : Sweep.Pivot.OrderTable (Order69.Label a))
  (ord : Truth70.Valid O) (b : Base) (l : Block b.rows b.cols)
  [inst : DecidableEq A] (s : Schedule A) (vs : List (Stage a)) (T : Tests)
  (out : Output b.alphabet a A) (built : Run72.build O b l s vs T = some out)
  (x : b.pattern.Data) (mem : l ∈ b.lists)
  (acc : (Batch69.batch b (steps vs) T out.parts).description.Accepts x)
  (U : Ultra Trials) (div : Linear.Divisible (Formal Nat R)) (n : Nat) (hn : 0 < n)

include ord built mem acc in
theorem chain (h : Independent x l) :
    Aux71.Route out.top.chain s T ∧ Support71.Local out.top.chain ∧
      Chain65.Checks U hn div out.top.chain (Run71.prescription O b l x h div n out.top) := by
  revert inst
  induction s generalizing vs T with
  | start =>
    intro inst built
    cases vs with
    | cons => contradiction
    | nil =>
      simp only [Run72.build,Option.some.injEq] at built
      subst out
      exact ⟨Aux71.Route.base .start [] T,Marks68.bounded .start [] T,Start66.start U T n hn div⟩
  | play s z ih =>
    intro inst built
    letI := Table66.priorEq z
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [Run72.build] at built
      obtain ⟨q,hq,next⟩ := Option.bind_eq_some_iff.mp built
      have prev := Batch69.project b _ _ x acc q.parts
        (subset O b l s z v T q out next) (steps vs) (lower s z v T)
      obtain ⟨route,supp,before⟩ := ih vs (lower s z v T) q prev hq
      cases e : v.aux with
      | some w =>
        simp only [Run72.push,lower,e] at next route
        exact Pair72.advance O ord b l s z v.row v.ans T w.back w.width w.row w.ans q out
          next x h mem U div n hn _ _ acc route supp before
      | none =>
        simp only [Run72.push,lower,e,Run71.push] at next route
        split at next
        · rename_i ok
          obtain ⟨flags,seed⟩ := (Bool.and_eq_true _ _).mp ok
          cases Option.some.inj next
          have localAcc := Batch71.generated O s z v.ans v.row.step T b l (v.row.rows _)
            (v.row.obs z) _ _ x acc List.mem_cons_self
          have here := Edge72.advance O ord b l x h div U hn mem s z v.row v.ans T q.top _ _
            supp before flags seed localAcc
          simp only [Pass69.localOK,Bool.and_eq_true] at flags
          have eq := Table66.pass_eq s z v.ans v.row.step T ((Table66.checked_iff ..).mp flags.1.1.1).1
          have loc := Support71.answer q.top.chain s z v.row.step v.ans T
          rw [← eq] at loc here
          exact ⟨Aux71.Route.ordinary _ _ (Table66.generated _ _ _ _ _ flags.1.1.1) route,loc,here⟩
        · contradiction

end EH26.Frame.Run72
