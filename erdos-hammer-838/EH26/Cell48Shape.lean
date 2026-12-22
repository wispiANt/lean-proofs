module

public import EH26.Cell48Transfer

/-! Stack shape is first-order. The projection by one coordinate
is again an open stack. Every fiber is a bounded open interval,
possibly empty off that projection. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Lean.Grind.Field F] [LT F]

def iffTest (p q : Sentence) :=
  Sentence.both (.neg (.both p (.neg q))) (.neg (.both q (.neg p)))

theorem iffTest_iff (p q : Sentence) (e : Env F) :
    (iffTest p q).holds (ops F) e ↔ (p.holds (ops F) e ↔ q.holds (ops F) e) := by
  simp only [iffTest,Sentence.holds]
  grind

def interval (p : Sentence) : Sentence :=
  let g : Env Term := fun d i j => .var (d+2) i j
  .ex 1 1 (.ex 1 1 (.neg (.ex 1 1 (.neg (iffTest (Subst.apply (Subst.lift g) p)
    (.both (.less (.var 2 0 0) (.var 0 0 0)) (.less (.var 0 0 0) (.var 1 0 0))))))))

theorem interval_iff (p : Sentence) (e : Env F) :
    (interval p).holds (ops F) e ↔ ∃ l u : F, ∀ z : F, Fiber.Eval p e z ↔ l < z ∧ z < u := by
  unfold interval
  rw [Fiber.one]
  apply exists_congr
  intro l
  unfold Fiber.Eval
  rw [Fiber.one]
  apply exists_congr
  intro u
  rw [Fiber.Eval,Sentence.holds,Fiber.one]
  simp only [not_exists,Classical.not_not,Fiber.Eval,Sentence.holds]
  apply forall_congr'
  intro z
  let g : Env Term := fun d i j => .var (d+2) i j
  have real : Subst.Realizes g (Fiber.push u (Fiber.push l e)) e := fun _ _ _ => rfl
  rw [iffTest_iff]
  exact iff_congr (Subst.holds (Subst.extend_ok real (fun (_ _ : Fin 1) => z)) p) Iff.rfl

def shape : Nat → Sentence → Sentence
  | 0,p => p
  | n+1,p => .both (shape n (.ex 1 1 p)) (all n (interval p))

omit [Lean.Grind.Field F] in
theorem inside_length {bs : List (Band F)} {xs : List F} (h : Inside bs xs) :
    xs.length = bs.length := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [Inside]
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs => simp [ih h.2]

def Represents (n : Nat) (p : Sentence) (e : Env F) (bs : List (Band F)) :=
  bs.length = n ∧ OpenStack bs ∧ ∀ xs : List F, xs.length = n → (Inside bs xs ↔ test p e xs)

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F]

theorem shape_iff (n : Nat) (p : Sentence) (e : Env F) :
    (shape n p).holds (ops F) e ↔ ∃ bs, Represents n p e bs := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro h
      refine ⟨[],rfl,trivial,fun xs len => ?_⟩
      rw [List.length_eq_zero_iff.mp len]
      exact iff_of_true trivial h
    rintro ⟨bs,len,_,eq⟩
    rw [List.length_eq_zero_iff.mp len] at eq
    exact (eq [] rfl).mp trivial
  | succ n ih =>
    rw [shape,Sentence.holds,ih,all_iff]
    constructor
    · rintro ⟨⟨bs,len,open',eq⟩,bands⟩
      have choose (xs : List F) : ∃ l u : F, xs.length = n →
          ∀ z, test p e (z::xs) ↔ l < z ∧ z < u := by
        by_cases k : xs.length = n
        · obtain ⟨l,u,t⟩ := (interval_iff p _).mp (bands xs k)
          exact ⟨l,u,fun _ => t⟩
        exact ⟨0,0,fun a => False.elim (k a)⟩
      let b : Band F := ⟨fun xs => (choose xs).choose,fun xs => (choose xs).choose_spec.choose⟩
      have ok (xs : List F) (k : xs.length = n) (z : F) :
          test p e (z::xs) ↔ b.atPoint xs z := (choose xs).choose_spec.choose_spec k z
      refine ⟨b::bs,by simp [len],⟨open',?_⟩,?_⟩
      · intro xs inside
        have k := (inside_length inside).trans len
        obtain ⟨z,h⟩ := (Fiber.one p _).mp ((eq xs k).mp inside)
        exact ⟨z,(ok xs k z).mp h⟩
      intro ys t
      cases ys with
      | nil => simp at t
      | cons z xs =>
        have k := Nat.succ.inj t
        exact ⟨fun v => (ok xs k z).mpr v.1,
          fun v => ⟨(ok xs k z).mp v,(eq xs k).mpr ((Fiber.one p _).mpr ⟨z,v⟩)⟩⟩
    rintro ⟨bs,len,open',eq⟩
    cases bs with
    | nil => simp at len
    | cons b bs =>
      refine ⟨⟨bs,Nat.succ.inj len,open'.1,?_⟩,?_⟩
      · intro xs k
        rw [test,Fiber.one]
        constructor
        · intro h
          obtain ⟨z,a⟩ := open'.2 xs h
          exact ⟨z,(eq (z::xs) (by simp [k])).mp ⟨a,h⟩⟩
        rintro ⟨z,a⟩
        exact ((eq (z::xs) (by simp [k])).mpr a).2
      intro xs k
      apply (interval_iff p _).mpr
      by_cases h : Inside bs xs
      · exact ⟨b.left xs,b.right xs,fun z => (eq (z::xs) (by simp [k])).symm.trans
          ⟨And.left,fun a => ⟨a,h⟩⟩⟩
      refine ⟨0,0,fun z => iff_of_false ?_ ?_⟩
      · exact fun a => h ((eq (z::xs) (by simp [k])).mpr a).2
      exact fun a => not_lt.mpr (Lean.Grind.Preorder.le_of_lt a.1) a.2

end EH26.Frame.Cell48
