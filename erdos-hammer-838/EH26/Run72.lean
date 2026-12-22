module

public import EH26.Pair72Sound
public import EH26.Wire72

/-! Each private sweep adds a batch part without consuming a public round. -/

@[expose] public section
namespace EH26.Frame.Run72
open Std Trajectory Cert50 Cert64 Run70 Wire72
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option maxHeartbeats 3000000
variable {a : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base) (l : Block b.rows b.cols)
  (s : Schedule A) (z : Round A B) (v : Stage a) (T : Tests)
  (q : Output b.alphabet a A) (out : Output b.alphabet a B)

def lower := match v.aux with
  | none => Boundary60.lower (Table66.pass s z v.ans v.row.step T).tests
  | some w => Pair72.lower s z v.row v.ans T w.back w.width w.row w.ans

def push := match v.aux with
  | none => Run71.push O b l s z v.row v.ans T q
  | some w => Pair72.push O b l s z v.row v.ans T w.back w.width w.row w.ans q

def build : {Y : Type} → [DecidableEq Y] → Schedule Y → List (Stage a) → Tests →
    Option (Output b.alphabet a Y)
  | _, _, .start, [], T => some ⟨.start T,[]⟩
  | _, _, .start, _::_, _ => none
  | _, _, .play _ _, [], _ => none
  | _, _, .play s z, v::vs, T =>
    letI := Table66.priorEq z
    (build s vs (lower s z v T)).bind (push O b l s z v T)

theorem subset (ok : push O b l s z v T q = some out) : q.parts ⊆ out.parts := by
  unfold push at ok
  split at ok
  · simp only [Run71.push] at ok
    split at ok
    · cases Option.some.inj ok
      exact fun _ h => List.mem_cons_of_mem _ h
    · contradiction
  · exact Pair72.subset O b l s z v.row v.ans T _ _ _ _ q out ok

theorem signs (ok : push O b l s z v T q = some out) (cs : List B) :
    Chain65.finalSigns out.top.chain cs =
      ((Table65.raw s z v.ans v.row.step T).recipe.table cs).map Prod.fst := by
  unfold push at ok
  split at ok
  · simp only [Run71.push] at ok
    split at ok
    · rename_i flags
      cases Option.some.inj ok
      simp only [Pass69.localOK,Bool.and_eq_true] at flags
      change ((Table66.pass s z v.ans v.row.step T).recipe.table cs).map Prod.fst = _
      rw [Table66.pass_eq _ _ _ _ _ ((Table66.checked_iff ..).mp flags.1.1.1.1).1]
      rfl
    · contradiction
  · exact Pair72.signs O b l s z v.row v.ans T _ _ _ _ q out ok cs

theorem positive (ok : push O b l s z v T q = some out) :
    0 < Cert64.depth out.top.chain.schedule := by
  unfold push at ok
  split at ok
  · simp only [Run71.push] at ok
    split at ok
    · cases Option.some.inj ok; exact Nat.zero_lt_succ _
    · contradiction
  · unfold Pair72.push at ok
    split at ok
    · cases Option.some.inj ok; exact Nat.zero_lt_succ _
    · contradiction

end EH26.Frame.Run72
