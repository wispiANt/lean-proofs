module

public import EH26.Source50

/-! A common extension for arbitrary partial elementary maps.
A finite diagram asks for arithmetic and order on finitely many old
elements, and agreement with the partial map on the indicated pairs.
The ultrafilter is chosen independently of the partial map. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical

variable {F : Type} [Lean.Grind.Field F] [LT F]

def Elementary (r : F → F → Prop) :=
  ∀ xs : List (F × F), (∀ x ∈ xs, r x.1 x.2) →
    ∀ e e' : Env F, (∀ d i j, (e d i j = 0 ∧ e' d i j = 0) ∨
      (e d i j,e' d i j) ∈ xs) → Same e e'

abbrev Key (F : Type) := F × F × Int
abbrev Diagrams (F : Type) := List (Key F)

namespace Diagram
variable (r : F → F → Prop)

private theorem get_at {X : Type} [BEq X] [LawfulBEq X] {l : List X} {x : X} (h : x ∈ l) :
    l.get ⟨_,List.idxOf_lt_length_of_mem h⟩ = x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y = x
    · subst y; simp
    have m : x ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    simpa [List.idxOf_cons,show (y == x) = false by simpa using e] using ih m

def pair (k : Key F) := (k.1,k.2.1)

def context (ks : Diagrams F) (p : F × F → F) : Env F := fun _ _ j =>
  match ks[j]? with
  | some k => if r k.1 k.2.1 then p (pair k) else 0
  | none => 0

theorem same (h : Elementary r) (ks : Diagrams F) :
    Same (context r ks Prod.fst) (context r ks Prod.snd) := by
  apply h ((ks.map pair).filter (fun x => decide (r x.1 x.2)))
  · intro x m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  intro d i j
  simp only [context]
  cases t : ks[j]? with
  | none => exact .inl ⟨rfl,rfl⟩
  | some k =>
    by_cases b : r k.1 k.2.1
    · simp only [if_pos b]
      exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k,List.mem_of_getElem? t,rfl⟩,
        decide_eq_true b⟩)
    exact .inl ⟨if_neg b,if_neg b⟩

def needed (k : Key F) :=
  [k.1,k.2.1,(ops F).int k.2.2,k.1+k.2.1,k.1*k.2.1]

def check (p : Prop) (q : Sentence) : Sentence := if p then q else .neg q

theorem check_ok (p : Prop) (q : Sentence) (e : Env F) :
    (check p q).holds (ops F) e ↔ (q.holds (ops F) e ↔ p) := by
  by_cases b : p <;> simp [check,b,Sentence.holds]

def clause (ks : Diagrams F) (k : Key F) : Sentence :=
  let a : F → Term := fun x => .var 0 0 ((ks.flatMap needed).idxOf x)
  let x := k.1
  let y := k.2.1
  .both (.equal (a ((ops F).int k.2.2)) (.int k.2.2)) <|
  .both (.equal (a (x+y)) (.add (a x) (a y))) <|
  .both (.equal (a (x*y)) (.mul (a x) (a y))) <|
  .both (check (x < y) (.less (a x) (a y))) <|
  .both (check (x = y) (.equal (a x) (a y))) <|
  if r x y then .equal (a x) (.var 1 0 (ks.idxOf k)) else .truth true

def Satisfies (p : F × F → F) (f : F → F) (k : Key F) :=
  let x := k.1
  let y := k.2.1
  f ((ops F).int k.2.2) = (ops F).int k.2.2 ∧
  f (x+y) = f x + f y ∧ f (x*y) = f x * f y ∧
  (f x < f y ↔ x < y) ∧ (f x = f y ↔ x = y) ∧
  (r x y → f x = p (pair k))

def interpret (ks : Diagrams F) (z : Matrix F 1 (ks.flatMap needed).length) (x : F) :=
  pad (z 0) ((ks.flatMap needed).idxOf x)

theorem clause_ok (ks : Diagrams F) (k : Key F) (m : k ∈ ks) (p : F × F → F)
    (z : Matrix F 1 (ks.flatMap needed).length) :
    (clause r ks k).holds (ops F) (extend (ops F) z (context r ks p)) ↔
    Satisfies r p (interpret ks z) k := by
  have t : ks[ks.idxOf k]? = some k := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m)]
    exact congrArg some (get_at m)
  by_cases b : r k.1 k.2.1 <;>
    simp only [clause,Sentence.holds,check_ok,Term.eval,extend,Nat.zero_lt_one,↓reduceDIte,
      Satisfies,interpret,pad,Subst.zero,context,t,b,↓reduceIte,true_implies,false_implies] <;> rfl

theorem finite (h : Elementary r) (ks : Diagrams F) :
    ∃ f, ∀ k ∈ ks, Satisfies r Prod.snd f k := by
  let xs := ks.flatMap needed
  let z : Matrix F 1 xs.length := fun _ => xs.get
  have old (k : Key F) (m : k ∈ ks) : Satisfies r Prod.fst (interpret ks z) k := by
    have e (x : F) (mx : x ∈ needed k) : interpret ks z x = x := by
      have t : x ∈ xs := List.mem_flatMap.mpr ⟨k,m,mx⟩
      exact (dif_pos (List.idxOf_lt_length_of_mem t)).trans (get_at t)
    unfold Satisfies
    dsimp only
    rw [e _ (by simp [needed]),e (k.1+k.2.1) (by simp [needed]),
      e (k.1*k.2.1) (by simp [needed]),e k.1 (by simp [needed]),e k.2.1 (by simp [needed])]
    exact ⟨rfl,rfl,rfl,Iff.rfl,Iff.rfl,fun _ => rfl⟩
  let test := Sentence.ex 1 xs.length (.all ks (clause r ks))
  have ok : test.holds (ops F) (context r ks Prod.fst) :=
    ⟨z,(Sentence.all_iff _ _ _ _).mpr fun k m => (clause_ok r ks k m _ z).mpr (old k m)⟩
  obtain ⟨w,b⟩ := (same r h ks test).mp ok
  exact ⟨interpret ks w,fun k m =>
    (clause_ok r ks k m _ w).mp ((Sentence.all_iff _ _ _ _).mp b k m)⟩
end Diagram

def diagonal (U : Ultra (Diagrams F)) : Map F (U.Power F) where
  map x := U.pack (fun _ => x)
  int _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  lt _ _ := U.const _
  eq _ _ := Ultra.pack_eq.trans (U.const _)

theorem common (F : Type) [Lean.Grind.Field F] [LT F] :
    ∃ U : Ultra (Diagrams F), ∀ r : F → F → Prop, Elementary r →
      ∃ φ : Map F (U.Power F), ∀ x y, r x y → φ.map x = (diagonal U).map y := by
  obtain ⟨U,fine⟩ := Ultra.fine (Key F)
  refine ⟨U,fun r h => ?_⟩
  obtain ⟨f,t⟩ := Classical.axiomOfChoice (Diagram.finite r h)
  have ok (x y : F) (n : Int) :=
    U.mono (fine (x,y,n)) (fun ks m => t ks _ m)
  let a (x : F) := U.pack (fun ks => f ks x)
  have lt (x y : F) : a x < a y ↔ x < y :=
    (U.congr (U.mono (ok x y 0) (fun _ u => u.2.2.2.1))).trans (U.const _)
  have eq (x y : F) : a x = a y ↔ x = y :=
    Ultra.pack_eq.trans ((U.congr (U.mono (ok x y 0) (fun _ u => u.2.2.2.2.1))).trans (U.const _))
  refine ⟨⟨a,fun n => ?_,fun x y => ?_,fun x y => ?_,lt,eq⟩,fun x y m => ?_⟩
  · exact Ultra.pack_eq.mpr (U.mono (ok 0 0 n) (fun _ u => u.1))
  · exact Ultra.pack_eq.mpr (U.mono (ok x y 0) (fun _ u => u.2.1))
  · exact Ultra.pack_eq.mpr (U.mono (ok x y 0) (fun _ u => u.2.2.1))
  · exact Ultra.pack_eq.mpr (U.mono (ok x y 0) (fun _ u => u.2.2.2.2.2 m))

end EH26.Frame.Option50
