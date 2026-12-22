module

public import EH26.Fixed70Chain

/-! Only the last recipe matters to alignment. This remains applicable
when private rows break equality with the public schedule's build. -/

@[expose] public section
namespace EH26.Frame.Support71
open Std Trajectory Cert50 Linear Lead52 Chain65 Marks68
open Cert64 (Chain Step)
variable {a n : Nat} {X B M : Type}

def Local (q : Chain X) := ∀ xs, xs.length ∉ support q → previous q xs = []

theorem answer (q : Chain X) (s : Schedule X) (z : Round X B) (p : Step)
    (ans : Cert64.Answer) (T : Tests) :
    Local (.answer q p (Table65.pass s z ans p T)) := by
  intro xs no
  change (List.map _ (List.map _ (termsAt T xs.length))) = []
  rw [absent T _ no,List.map_nil,List.map_nil]

theorem fixed [DecidableEq B] (q : Chain X) (s : Schedule X) (z : Round X B)
    (ans : Cert64.Answer) (p : Step) (T : Tests) :
    Local (Fixed70.push s z ans p T q) := by
  intro xs no
  change (List.map _ (List.map _ (termsAt T xs.length))) = []
  have miss : xs.length ∉ T.map Prod.fst := fun e => no (List.mem_append_left _ e)
  rw [absent T _ miss,List.map_nil,List.map_nil]

variable [DecidableEq B] (C : Syntax60.Cert X B) (u : Truth67.Menu B a) (q : Chain X)

theorem tuple_signs (made : Local q) (ok : check C u q = true) (cs : List B) :
    previous q (cs.map C.l.prior) = (observations u C.tests cs).map Prod.fst := by
  by_cases mem : cs.length ∈ C.tests.map Prod.fst ++ support q
  · exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) cs
      (Lead52.listed cs C.l.new C.l.allB))
  simp only [List.mem_append,_root_.not_or] at mem
  rw [observations,absent _ _ mem.1,List.map_nil,List.map_nil]
  exact made _ (by rw [List.length_map]; exact mem.2)

variable [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
  [Lean.Grind.OrderedAdd M] {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {P : Prescription X M}

theorem signEq (made : Local q) (ok : check C u q = true)
    (run : Checks U hn div q P) (f : Nat → B) :
    Incoming64.signs C n P f = signList u C.tests (Report68.physical C.l.back n f) := by
  let x := C.l.prior ∘ f ∘ Pass62.pos C.l.back n
  have e : word n x = (Report68.physical C.l.back n f).map C.l.prior := by
    rw [Report68.physical,List.map_map]; rfl
  change (P (word n x)).map Prod.fst = _
  rw [flat q run x,e,parts_map,List.flatMap_map,signList]
  exact congrArg (fun g => (parts (Report68.physical C.l.back n f)).flatMap g)
    (funext (tuple_signs C u q made ok))

end EH26.Frame.Support71

namespace EH26.Frame.Support71
open Std Trajectory Cert50 Test69 Pivot69
open EH25.SweepOnline (orient orient_map)
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a : Nat}
  (z : Round A B)

open Align69 (right)
variable (C : Syntax60.Cert A B) (u : Truth67.Menu B a)
  (rows : Slots68.Rows z.new.length a) (q : Cert64.Chain A)

theorem aligned (same : C.l = z) (nd : z.new.Nodup)
    (shape : Shape68.check C (code z) rows = true)
    (made : Local q) (ok : Marks68.check C u q = true) :
    Aligned u C.tests z.back (decode z) rows (legal z) := by
  have sz := Shape68.sound C (code z) rows shape
  constructor
  · intro x y hy pat _ eq
    have prior : z.prior (decode z x) = z.prior (decode z y) := of_decide_eq_true hy
    unfold observed
    rw [← Word53.count_ok,← Word53.count_ok,← Support71.tuple_signs C u q made ok,
      ← Support71.tuple_signs C u q made ok,same]
    apply congrArg (fun cs => Word53.countNZ (Marks68.previous q cs))
    simp only [List.map_map,orient_map]
    apply congrArg (orient z.back)
    apply List.map_congr_left
    intro p hp
    by_cases e : p.2 = .eq
    · simp [e,eq p hp e,prior]
    · simp [e]
  · intro x y _
    have e := sz.optionCol (decode z x) (decode z y)
    have f := sz.column (decode z y)
    rw [right z nd,right z nd] at e
    rw [right z nd] at f
    exact e.trans f.symm
  · intro x y _
    have e := sz.optionQ (decode z x) (decode z y)
    rw [right z nd,right z nd] at e
    exact e.trans sz.common.symm

end EH26.Frame.Support71
