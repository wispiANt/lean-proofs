module

public import BM.Statement
public import BM.Coefficients
public import BM.Projection

@[expose] public section

/-! The per-position mixed formula for V(x) = C u and positive coordinates
with prescribed values. C is free and shared by the positions. -/
namespace BM.Local
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open BM.Lift
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G} {d r : Nat}

noncomputable def block (e : Env F) : {n : Nat} → Vec F n → Env F
  | 0, _ => e
  | n+1, x => adj (block e (n:=n) (fun i => x i.succ)) (x 0)

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem raised (e : Env F) (x : Vec F d) (t : Term) :
    (raiseTerm d t).eval (ops F) (block e x) = t.eval (ops F) e := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [raiseTerm,block,adj,Term.up_eval]
    exact ih _

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem readAt (e : Env F) (x : Vec F d) (i : Fin d) :
    (varAt i).eval (ops F) (block e x) = x i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact adj_eval (block e (fun i : Fin n => x i.succ)) (x 0)
    | succ i => exact ih (fun j => x j.succ) i

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem binds (v : Valuation F G) (e : Env F) (w : Nat → G) (n : Nat) (p : Valued.Formula) :
    (Joint.bindFields n p).holds v e w ↔ ∃ x : Vec F n, p.holds v (block e x) w := by
  induction n generalizing p with
  | zero =>
    exact ⟨fun h => ⟨fun _ => 0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    have eq : Joint.bindFields (n+1) p = Joint.bindFields n (.exF p) := by
      clear ih
      induction n with
      | zero => rfl
      | succ n h => exact congrArg Valued.Formula.exF h
    rw [eq,ih]
    constructor
    · rintro ⟨x,y,h⟩
      refine ⟨fun i => Fin.cases (motive:=fun _ => F) y x i,?_⟩
      simpa only [block,Fin.cases_zero,Fin.cases_succ] using h
    · rintro ⟨x,h⟩
      exact ⟨fun i => x i.succ,x 0,h⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem all_iff (v : Valuation F G) (e : Env F) (w : Nat → G)
    (p : Fin r → Valued.Formula) :
    (all (List.finRange r) p).holds v e w ↔ ∀ i, (p i).holds v e w := by
  suffices ∀ xs, (all xs p).holds v e w ↔ ∀ i ∈ xs, (p i).holds v e w by
    simpa [List.finRange] using this (List.finRange r)
  intro xs
  induction xs <;> simp_all [all,Valued.Formula.holds,Sentence.holds]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sum_code {A : Type} (as : List A) (f : A → Term) (e : Env F) :
    (as.foldr (fun i t => Term.add (f i) t) (Term.int 0)).eval (ops F) e =
      total as (fun i => (f i).eval (ops F) e) := by
  induction as with
  | nil => exact Lean.Grind.Ring.intCast_zero
  | cons a as ih =>
    rw [List.foldr_cons,Term.eval,ih]
    rfl

theorem lift_iff (v : Valuation F G) (e : Env F) (w : Nat → G)
    (ws : List (Word d)) (C : Fin r → Vec Term (ws.length+1)) :
    (liftTest ws C).holds v e w ↔
      ∃ (x : Vec F d) (u : Vec F r),
        (∀ i, 0 < u i ∧ v.val (u i) = w i.val) ∧
        ∀ j, column ws x j =
          total (List.finRange r) (fun i => u i * (C i j).eval (ops F) e) := by
  simp only [liftTest,binds,Valued.Formula.holds,all_iff]
  apply exists_congr
  intro x
  apply exists_congr
  intro u
  apply and_congr
  · apply forall_congr'
    intro i
    simp only [positive,Valued.Formula.holds,Sentence.holds,Term.eval,Lin.eval,
      readAt,Subst.zero,show (ops F).lt = (· < ·) by rfl]
    unfold value
    split <;> grind
  · apply forall_congr'
    intro j
    rw [equation,Valued.Formula.holds,Sentence.holds,
      product_code _ (fun i => raiseTerm r (varAt i)),
      sum_code _ (fun i => Term.mul (varAt i) (raiseTerm r (raiseTerm d (C i j))))]
    simp only [raised,readAt,Term.eval,column]
    rfl

/-- Joint projection of a shared matrix and all its position lifts.
The coordinates of the common tuple are bound in stack order. -/
theorem project (h : Laws v) (n : Nat) (ws : List (Word d))
    (C : Fin r → Vec Term (ws.length+1)) (extra : List Term)
    (s : Term → Sign) (ys : List G)
    (len : ys.length = ((liftTest ws C).observations ++ extra).length)
    {I : Type} (w : I → List G) :
    let p := liftTest ws C
    let ts := p.observations ++ extra
    (Joint.accepts n s ts ys ∧
      ∀ i, Menu.run s (Menu.answers (ys.take p.observations.length ++ w i)) p.menu = true) ↔
    ∃ cs : List F, cs.length = n ∧
      (∀ t ∈ ts, Menu.signs (Joint.pack cs) t = s t) ∧
      obs v (Joint.pack cs) ts = ys ∧
      ∀ i, ∃ (x : Vec F d) (u : Vec F r),
        (∀ j, 0 < u j ∧ v.val (u j) = coordinate (w i) j.val) ∧
        ∀ j, column ws x j =
          total (List.finRange r) (fun l => u l * (C l j).eval (ops F) (Joint.pack cs)) := by
  dsimp only
  rw [Joint.simultaneous h n _ extra s ys len w]
  simp only [lift_iff]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem lookup {A : Type} [BEq A] [LawfulBEq A] (xs : List A) (f : A → F)
    (a : A) (ha : a ∈ xs) :
    (Term.var (xs.idxOf a) 0 0).eval (ops F) (Joint.pack (xs.map f).reverse) = f a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    have eq : Joint.pack ((b::xs).map f).reverse = adj (Joint.pack (xs.map f).reverse) (f b) := by
      simp [Joint.pack]
    rw [eq]
    by_cases e : a = b
    · subst b
      rw [List.idxOf_cons_self]
      exact adj_eval _ _
    rw [List.idxOf_cons,show (b == a) = false by simp [Ne.symm e]]
    exact ih ((List.mem_cons.mp ha).resolve_left e)

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem represent (C : Fin r → Vec F d) :
    ∃ cs : List F, cs.length = (slots r d).length ∧
      ∀ i j, (matrix r d i j).eval (ops F) (Joint.pack cs) = C i j := by
  let f := fun z : Fin r × Fin d => C z.1 z.2
  refine ⟨((slots r d).map f).reverse,by simp,fun i j => lookup (slots r d) f (i,j) ?_⟩
  exact List.mem_flatMap.mpr ⟨i,by simp [List.finRange],List.mem_map.mpr
    ⟨j,by simp [List.finRange],rfl⟩⟩

end BM.Local
