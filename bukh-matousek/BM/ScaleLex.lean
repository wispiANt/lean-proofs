module

public import BM.ScaleRealize
public import BM.CompileOrder

@[expose] public section

/-! Finite lexicographic powers used to realize a certificate at any length. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Sweep.Scalar.Field
variable {X G : Type} [IntModule G]

scoped instance piModule : IntModule (X → G) where
  zero := fun _ => 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _

theorem piDiv (d : Divisible G) : Divisible (X → G) := by
  intro n f
  exact ⟨fun i => (d n (f i)).choose,funext fun i => (d n (f i)).choose_spec⟩

theorem dot_apply (r : Row) (xs : List (X → G)) (i : X) :
    dot r xs i = dot r (xs.map (· i)) := by
  induction r generalizing xs with
  | nil => rfl
  | cons a r ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change a • x i + dot r xs i = a • x i + dot r (xs.map (· i))
      rw [ih]

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

def lexLT : List X → (X → G) → (X → G) → Prop
  | [], _, _ => False
  | i::is, f, g => f i < g i ∨ (f i = g i ∧ lexLT is f g)

def lex (is : List X) : Comparison (X → G) where
  lt := lexLT is
  irrefl f := by induction is <;> simp_all [lexLT,Preorder.lt_irrefl]
  trans := by
    intro f g h
    induction is with
    | nil => simp [lexLT]
    | cons i is ih => simp only [lexLT]; grind
  split := by
    intro f g
    induction is with
    | nil => simp [lexLT]
    | cons i is ih =>
      intro lt h
      simp only [lexLT] at lt ⊢
      have := fun x => ih x h
      grind
  add := by
    intro a b c
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [lexLT,ih]
      change (a i + c i < b i + c i ∨ a i + c i = b i + c i ∧ _) ↔ _
      grind
  scale := by
    intro n a b
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [lexLT,ih]
      change ((n+1) • a i < (n+1) • b i ∨ (n+1) • a i = (n+1) • b i ∧ _) ↔ _
      have h := scale_lt n (x:=a i) (y:=b i)
      have k := scale_lt n (x:=b i) (y:=a i)
      grind

theorem lex_zero {is : List X} {f : X → G} (h : ∀ i ∈ is, f i = 0) :
    (lex is).sign f = .zero := by
  have e : ¬lexLT is f 0 ∧ ¬lexLT is 0 f := by
    induction is with
    | nil => simp [lexLT]
    | cons i is ih =>
      have hi := h i (by simp)
      have k := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [lexLT,hi,show (0 : X → G) i = 0 from rfl,Preorder.lt_irrefl]
      simp [k]
  simp [Comparison.sign,lex,e]

theorem lex_lead {is : List X} {f : X → G} {a : X} {lt : X → X → Prop}
    (order : is.Pairwise lt) (mem : a ∈ is) (nz : f a ≠ 0)
    (prior : ∀ i ∈ is, lt i a → f i = 0) :
    (lex is).sign f = sgn (f a) := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨h,ord⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp mem with rfl|m
    · simp only [Comparison.sign,lex,lexLT,sgn]
      have e : (0 : X → G) a = 0 := rfl
      grind
    have eq := prior i (by simp) (h _ m)
    have k := ih ord m (fun j hj => prior j (List.mem_cons_of_mem _ hj))
    simp only [Comparison.sign,lex,lexLT] at k ⊢
    have e : (0 : X → G) i = 0 := rfl
    grind
end BM.Scale
