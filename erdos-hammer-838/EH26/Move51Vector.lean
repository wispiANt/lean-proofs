module

public import EH26.Move51Raw

/-! A single finite vector binds the current Z row and all answer
tuples. Reserve a block for each entry in the finite answer alphabet.
Repeated colors use their first occurrence. The move ignores blocks
of incompatible colors, so no hypothesis is made on those tuples. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50 Cert50 Scheme50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}


theorem first (l : Round A B) (b : B) : l.new[l.new.idxOf b]? = some b := by
  suffices ∀ xs : List B, b ∈ xs → xs[xs.idxOf b]? = some b from this _ (l.allB b)
  intro xs h
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : a = b
    · subst a; simp
    have u := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    simpa [List.idxOf_cons,show (a == b) = false by simpa using e] using u

variable (P : Placed s l c v iv J deg)

def count := l.width + l.new.length * P.N.vs.length

def slot (k : Fin l.width) : Fin (count P) :=
  ⟨k.val,Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right ..)⟩

def address (b : B) (k : Fin P.N.vs.length) : Fin (count P) :=
  ⟨l.width + (k.val + l.new.idxOf b * P.N.vs.length),by
    unfold count
    have u : l.new.idxOf b + 1 ≤ l.new.length := List.idxOf_lt_length_iff.mpr (l.allB b)
    have v := Nat.mul_le_mul_right P.N.vs.length u
    rw [Nat.succ_mul] at v
    omega⟩

variable {K : Type} [Zero K]

def z (w : Fin (count P) → K) (k : Nat) :=
  if h : k < l.width then w (slot P ⟨k,h⟩) else 0

def out (w : Fin (count P) → K) (b : B) :=
  List.ofFn (fun k => w (address P b k))

omit [Zero K] in
theorem out_length (w : Fin (count P) → K) (b : B) :
    (out P w b).length = P.N.vs.length := List.length_ofFn

def pack (x : Nat → K) (ys : B → List K) (j : Fin (count P)) :=
  if j.val < l.width then x j.val else
    let i := j.val - l.width
    let n := P.N.vs.length
    (ys (l.new[i / n]?.getD l.dummy))[i % n]?.getD 0

theorem pack_z (x : Nat → K) (ys : B → List K) (k : Nat) (h : k < l.width) :
    z P (pack P x ys) k = x k := by
  simp [z,h,slot,pack]

theorem pack_address (x : Nat → K) (ys : B → List K) (b : B) (k : Fin P.N.vs.length) :
    pack P x ys (address P b k) = (ys b)[k.val]?.getD 0 := by
  have pos : 0 < P.N.vs.length := Nat.zero_lt_of_lt k.isLt
  simp only [pack,address,Nat.not_lt_of_ge (Nat.le_add_right ..),if_false,
    Nat.add_sub_cancel_left,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt k.isLt,
    Nat.zero_add,first,Option.getD_some,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt k.isLt]

theorem pack_out (x : Nat → K) (ys : B → List K) (b : B)
    (len : (ys b).length = P.N.vs.length) :
    out P (pack P x ys) b = ys b := by
  apply List.ext_getElem ((out_length P _ _).trans len.symm)
  intro i hi h
  simp only [out,List.getElem_ofFn,pack_address,List.getElem?_eq_getElem h]
  rfl

end EH26.Frame.Move51
