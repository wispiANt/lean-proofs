module

public import EH26.UniWitness

/-! Counting distinct roots in a rational open interval. Each root
in the interval contributes four to the two strict-sign moments. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R
open Tree Poly Moments

def Isolator.tests (i : Isolator) : Tests Term :=
  [([.int (-i.lower.num), .int i.lower.den],.pos),
   ([.int (-i.upper.num), .int i.upper.den],.neg)]

theorem read_eq (t : Tree Int) :
    t.read intOps Sign.ofInt (empty intOps) = run library.laws.toGround zeroEnv t := by
  induction t with
  | leaf => rfl
  | ask a f ih =>
    unfold zeroEnv
    rw [run_ask,empty_eval library.laws.toGround,library.laws.sign]
    exact ih _

def Isolator.query4 (i : Isolator) (q : List Int) : Int :=
  (expand (i.coeff.map Term.int) (q.map Term.int) i.tests).read intOps Sign.ofInt (empty intOps)

theorem Isolator.query_eq (i : Isolator) (q : List Int) :
    i.query4 q = total library.laws.toGround (q.map (ops R).int)
      (specialize (ops R) zeroEnv i.tests) (polynomial i.coeff).roots := by
  rw [query4,read_eq]
  have e := expand_eq library.laws.toMoments zeroEnv (i.coeff.map Term.int) (q.map Term.int) i.tests
  rw [e]
  have r (l : List R) : (P.algebra R).H l = P.H l := by
    apply P.ext; intro x
    exact (P.algebra R).eval_H x l
  have t : library.laws.toMoments.roots (spec (ops R) zeroEnv (i.coeff.map Term.int)) =
      (polynomial i.coeff).roots := by
    change ((P.algebra R).H (spec _ _ _)).roots = _
    rw [r]; simp only [spec,List.map_map,Function.comp_def,Term.eval,polynomial]
  rw [t]; simp only [spec,List.map_map,Function.comp_def,Term.eval]

def Isolator.count4 (i : Isolator) : Int := i.query4 [1]

theorem Isolator.count_eq (i : Isolator) :
    i.count4 = total library.laws.toGround [(ops R).int 1]
      (specialize (ops R) zeroEnv i.tests) (polynomial i.coeff).roots :=
  i.query_eq [1]

theorem lower_eq (q : Rat) (x : R) :
    eval (ops R) x [(ops R).int (-q.num),(ops R).int q.den] =
      x * (ops R).int q.den - (ops R).int q.num := by
  simp only [eval,ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_zero]
  grind

open scoped Classical in
theorem Isolator.weight_eq (i : Isolator) (x : R) :
    weight library.laws.toGround x (specialize (ops R) zeroEnv i.tests) =
      if rat i.lower < x ∧ x < rat i.upper then 4 else 0 := by
  classical
  simp only [tests,specialize_cons,spec_cons,spec_nil,Term.eval,weight,lower_eq]
  have l := mul_lt_den i.lower (rat i.lower) x
  have u := mul_lt_den i.upper x (rat i.upper)
  rw [rat_num] at l u
  have pos (a b : R) : sign (a-b) = .pos ↔ b < a := by
    simp only [sign]; split <;> grind
  have neg (a b : R) : sign (a-b) = .neg ↔ a < b := by
    simp only [sign]; split <;> grind
  have eq : library.laws.sgn = sign := rfl
  simp only [factor,eq,pos,neg,l,u,specialize,List.map_nil,weight]
  split <;> split <;> split <;> grind

def inside (i : Isolator) (x : R) := rat i.lower < x ∧ x < rat i.upper

open scoped Classical in
theorem Isolator.total_eq (i : Isolator) (xs : List R) :
    total library.laws.toGround [(ops R).int 1] (specialize (ops R) zeroEnv i.tests) xs =
    4 * ((xs.filter (fun x => decide (inside i x))).length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,ih,i.weight_eq,eval_scalar library.laws.toRing,library.laws.sign]
    change (1:Int) * _ + _ = _
    by_cases h : inside i x
    · simp [h,show rat i.lower < x ∧ x < rat i.upper from h]; omega
    · simp [h,show ¬(rat i.lower < x ∧ x < rat i.upper) from h]

def Isolator.unique (i : Isolator) := decide (i.count4 = 4)

open scoped Classical in
theorem Isolator.unique_iff (i : Isolator) :
    i.unique = true ↔ ∃ x, ∀ y, i.accept y ↔ y = x := by
  let ys := (polynomial i.coeff).roots.filter fun x => decide (inside i x)
  have m (x : R) : x ∈ ys ↔ polynomial i.coeff ≠ 0 ∧ i.accept x := by
    simp only [ys,List.mem_filter,decide_eq_true_eq,P.mem,inside,accept]; grind
  rw [unique,decide_eq_true_eq,i.count_eq,i.total_eq]
  change 4 * (ys.length:Int) = 4 ↔ _
  constructor
  · intro h
    obtain ⟨x,e⟩ := List.length_eq_one_iff.mp (show ys.length = 1 by omega)
    have hn := ((m x).mp (by rw [e]; simp)).1
    refine ⟨x,fun y => ?_⟩
    have := m y
    rw [e,List.mem_singleton,and_iff_right hn] at this
    exact this.symm
  · rintro ⟨x,h⟩
    obtain ⟨a,b,e⟩ := (h x).mpr rfl
    have hn : polynomial i.coeff ≠ 0 := by
      intro z
      obtain ⟨y,t,v⟩ := P.between b
      have := (h y).mp ⟨by grind,v,by rw [z]; rfl⟩
      grind
    have d : ys.Nodup := (List.filter_sublist).nodup (P.nodup _)
    have t : x ∈ ys := (m _).mpr ⟨hn,(h x).mpr rfl⟩
    have w (y) (k : y ∈ ys) : y = x := (h y).mp ((m y).mp k).2
    generalize ys = l at *
    cases l with
    | nil => contradiction
    | cons y l =>
      have e' := w y List.mem_cons_self
      cases l with
      | nil => rfl
      | cons z l =>
        have := w z (by simp)
        have := (List.nodup_cons.mp d).1
        grind

end EH26.Sweep.Scalar.Field.Uni.R
