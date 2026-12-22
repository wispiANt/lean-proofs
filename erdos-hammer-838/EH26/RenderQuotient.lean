module

public import EH26.RenderStrategy

/-! A concrete ordered-ring signature on rational Cauchy names modulo
vanishing difference. The compiler's geometric correctness needs no
library facts. Boolean evaluation separately takes a scalar decider. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

def same : Setoid Name where
  r x y := Equivalent x.val y.val
  iseqv := ⟨fun x e h => ⟨0,fun _ _ => by grind⟩,fun h => Equivalent.symm h,
    fun h t => Equivalent.trans h t⟩

abbrev Real := Quotient same

def number (x : Name) : Real := Quotient.mk same x

theorem number_eq (x y : Name) : number x = number y ↔ Equivalent x.val y.val :=
  ⟨Quotient.exact,fun h => by apply Quotient.sound; exact h⟩

theorem plus {a b c d : Name} (u : same.r a b) (v : same.r c d) :
    number (ops.add a c) = number (ops.add b d) := by
  apply (number_eq _ _).mpr
  change Equivalent a.val b.val at u
  change Equivalent c.val d.val at v
  intro e he
  have eq := Rat.div_mul_cancel (a:=e) (show (2:Rat) ≠ 0 by decide)
  have p : 0 < e/2 := by grind
  apply ((u _ p).and (v _ p)).mono
  intro n h
  change -e < (a.val n + c.val n) - (b.val n + d.val n) ∧
    (a.val n + c.val n) - (b.val n + d.val n) < e
  grind

def reals : Ops Real where
  int i := number (ops.int i)
  add := Quotient.lift₂ (fun a b => number (ops.add a b)) (fun _ _ _ _ => plus)
  mul := Quotient.lift₂ (fun a b => number (ops.mul a b)) (fun a _ _ d u v =>
    Quotient.sound (Equivalent.mul u v a.property d.property))
  lt := Quotient.lift₂ ops.lt (fun _ _ _ _ u v => propext (Equivalent.pos (Equivalent.sub v u)))

def numbers (ρ : Env Name) : Env Real := fun i j k => number (ρ i j k)

theorem eval_number (ρ : Env Name) (t : Term) :
    t.eval reals (numbers ρ) = number (t.eval ops ρ) := by
  induction t with
  | int | var => rfl
  | add _ _ ih jh | mul _ _ ih jh =>
    rw [Term.eval,ih,jh]
    rfl

def matrix {k d : Nat} (M : Matrix Name k d) : Matrix Real k d :=
  fun i j => number (M i j)

theorem onto {k d : Nat} (M : Matrix Real k d) : ∃ N, matrix N = M := by
  have rep (x : Real) : ∃ y, number y = x := by
    induction x using Quotient.ind with
    | _ y => exact ⟨y,rfl⟩
  exact ⟨fun i j => (rep (M i j)).choose,by funext i j; exact (rep _).choose_spec⟩

theorem numbers_extend (ρ : Env Name) {k d : Nat} (M : Matrix Name k d) :
    EH26.Sweep.Scalar.extend reals (matrix M) (numbers ρ) =
      numbers (EH26.Sweep.Scalar.extend ops M ρ) := by
  funext l i j
  cases l with
  | zero =>
    simp only [numbers,EH26.Sweep.Scalar.extend]
    split
    · split <;> rfl
    · rfl
  | succ => rfl

theorem transfer (p : Form) (ρ : Env Name) :
    p.compile.holds reals (numbers ρ) ↔ p.eval ρ := by
  induction p generalizing ρ with
  | truth => rfl
  | lt a b =>
    rw [Form.compile,Sentence.holds,eval_number,eval_number]
    rfl
  | both _ _ ih jh =>
    rw [Form.compile,Sentence.holds,ih,jh,Form.both_iff]
  | neg _ ih =>
    rw [Form.compile,Sentence.holds,ih,Form.neg_iff]
  | ex k d p ih =>
    rw [Form.compile,Sentence.holds,Form.ex_iff]
    constructor
    · rintro ⟨M,h⟩
      obtain ⟨N,rfl⟩ := onto M
      rw [numbers_extend,ih] at h
      exact ⟨N,h⟩
    · rintro ⟨N,h⟩
      exact ⟨matrix N,by rw [numbers_extend,ih]; exact h⟩

variable {k c : Nat} {A : Nat → Code}

def sentence (a : Arena k c A) : Sentence := (fixed a).compile

theorem sentence_iff (a : Arena k c A) :
    (sentence a).holds reals (empty reals) ↔ a.Won :=
  (transfer _ (empty ops)).trans (fixed_won _ a)

end EH26.Geo.Words.Game.Render
