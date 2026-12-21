module

public import BM.Statement
public import BM.Branches
public import BM.Scale

@[expose] public section

/-! Branch a local menu on exact signs of integer rows. Common queries
discard their zero prefix. Unary queries read the common prefix followed
by a single position vector. -/
namespace BM.Compile
open scoped Classical
open Lean.Grind Std EH26.Frame.Linear EH26.Sweep.Scalar EH26.Sweep.Scalar.Field
open EH26.Valued (Menu)
open BM.Scale
variable {G : Type} [IntModule G] [LT G]

theorem paths_iff (s : Term → Sign) (xs : List G) (m : Menu Bool) :
    Menu.run s (Menu.answers xs) m = true ↔
      ∃ l ∈ paths s m, ∀ a ∈ l, sgn (dot a.1 xs) = a.2 := by
  induction m with
  | leaf b => cases b <;> simp [paths,Menu.run]
  | signAt t k ih => exact ih _
  | query r y n hy hn =>
    rw [Menu.run,paths]
    simp only [List.mem_append,List.mem_map,Menu.answers,decide_eq_true_eq]
    constructor
    · intro w
      split at w
      · next neg =>
        obtain ⟨l,a,b⟩ := hy.mp w
        exact ⟨(r,.neg)::l,.inl (.inl ⟨l,a,rfl⟩),
          List.forall_mem_cons.mpr ⟨by simp [sgn,neg],b⟩⟩
      next notneg =>
        obtain ⟨l,a,b⟩ := hn.mp w
        by_cases z : dot r xs = 0
        · exact ⟨(r,.zero)::l,.inl (.inr ⟨l,a,rfl⟩),
            List.forall_mem_cons.mpr ⟨by simp only [sgn,ite_eq_right notneg,ite_eq_left z],b⟩⟩
        exact ⟨(r,.pos)::l,.inr ⟨l,a,rfl⟩,
          List.forall_mem_cons.mpr ⟨by simp [sgn,notneg,z],b⟩⟩
    · rintro ⟨_,(⟨l,a,rfl⟩|⟨l,a,rfl⟩)|⟨l,a,rfl⟩,w⟩
      all_goals
        obtain ⟨b,h⟩ := List.forall_mem_cons.mp w
        simp only [sgn] at b
        split <;> first | exact hy.mpr ⟨l,a,h⟩ | exact hn.mpr ⟨l,a,h⟩ | grind

omit [LT G] in
theorem strip (q : Nat) (y : List G) (r : Row) :
    dot r (List.replicate q 0 ++ y) = dot (r.drop q) y := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    cases r with
    | nil => simp [dot]
    | cons a r =>
      rw [List.replicate_succ,List.cons_append,dot,IntModule.zsmul_zero,AddCommMonoid.zero_add,
        ih,List.drop_succ_cons]

omit [LT G] in
theorem split_dot (q : Nat) (y w : List G) (r : Row) (le : q ≤ y.length) :
    dot r (y.take q ++ w) = dot (r.take q) y + dot (r.drop q) w := by
  induction q generalizing r y with
  | zero => simp [dot,AddCommMonoid.zero_add]
  | succ q ih =>
    cases y with
    | nil => simp at le
    | cons a y =>
      cases r with
      | nil => simp [dot,AddCommMonoid.zero_add]
      | cons b r =>
        rw [List.take_succ_cons,List.cons_append,dot,List.take_succ_cons,dot,List.drop_succ_cons,
          ih y r (by simpa using le),AddCommMonoid.add_assoc]

theorem globalAtom_iff (q : Nat) (a : Literal) (y : List G) (xs : List (List G)) :
    (globalAtom q a).holds y xs ↔ sgn (dot a.1 (List.replicate q 0 ++ y)) = a.2 := by
  rw [strip]
  constructor
  · intro h
    simpa [Test.ok,globalAtom,Test.val,AddCommMonoid.add_zero] using h [] (List.nil_sublist _) rfl
  intro h zs _ l
  have eq : zs = [] := List.length_eq_zero_iff.mp l
  simpa [Test.ok,globalAtom,Test.val,eq,AddCommMonoid.add_zero] using h

theorem unaryAtom_iff (q : Nat) (a : Literal) (y : List G) (xs : List (List G))
    (le : q ≤ y.length) :
    (unaryAtom q a).holds y xs ↔ ∀ w ∈ xs, sgn (dot a.1 (y.take q ++ w)) = a.2 := by
  simp only [split_dot q _ _ _ le]
  constructor
  · intro h w hw
    simpa [Test.ok,unaryAtom,Test.val,AddCommMonoid.add_zero] using
      h [w] (List.singleton_sublist.mpr hw) rfl
  intro h zs sub l
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp l
  simpa [Test.ok,unaryAtom,Test.val,AddCommMonoid.add_zero] using h w (List.singleton_sublist.mp sub)

end BM.Compile
