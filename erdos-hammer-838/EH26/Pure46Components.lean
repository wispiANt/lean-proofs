module

public import EH26.Gap45Transfer
public import EH26.ValuedRoots

/-! Name the two initial segments of every component
of a pure ordered-field predicate on one scalar line. The finite bound
comes from the polynomial sign tree. No valuation is used. -/

@[expose] public section
namespace EH26.Frame.Pure46
open Std Trajectory Valued.Variation EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open Gap45.Data

variable {F : Type} [Lean.Grind.Field F] [LT F]

def count (p : Sentence) := treeWeight (compile p)

/-- Apply a predicate to the scalar at depth i, skipping the other
scalar binders, with its original parameters starting at depth n. -/
def atDepth (i n : Nat) (p : Sentence) :=
  Subst.apply (fun l u v => match l with
    | 0 => .var i u v
    | j+1 => .var (n+j) u v) p

def change (p q : Sentence) :=
  Sentence.both (.neg (.both p q)) (.neg (.both (.neg p) (.neg q)))

def leq (i j : Nat) := Sentence.neg (.less (.var j 0 0) (.var i 0 0))

/-- Reaching rank k means at least k changes in truth up through x. -/
def reached (p : Sentence) : Nat → Sentence
  | 0 => .truth true
  | k+1 => .ex 1 1 (.both (leq 0 1) (.ex 1 1 (.both (leq 0 1)
      (.both (change (atDepth 0 3 p) (atDepth 1 3 p)) (atDepth 0 3 (reached p k))))))

def component (p : Sentence) (k : Nat) :=
  Sentence.both p (.both (reached p k) (.neg (reached p (k+1))))

/-- Q⁻ and Q⁺. An unused component name gives full and empty. -/
def lower (q : Sentence) := Sentence.neg (.ex 1 1 (.both (leq 0 1) (atDepth 0 2 q)))
def upper (q : Sentence) := Sentence.ex 1 1 (.both (leq 1 0) (atDepth 0 2 q))

def line (e : Env F) (p : Sentence) (x : F) := p.holds (ops F) (withOne x e)

theorem one (p : Sentence) (e : Env F) :
    (Sentence.ex 1 1 p).holds (ops F) e ↔ ∃ x, p.holds (ops F) (withOne x e) :=
  ex_scalar e p

theorem neg (p : Sentence) (e : Env F) :
    p.neg.holds (ops F) e ↔ ¬p.holds (ops F) e := Iff.rfl

theorem both (p q : Sentence) (e : Env F) :
    (p.both q).holds (ops F) e ↔ p.holds (ops F) e ∧ q.holds (ops F) e := Iff.rfl

private theorem change_iff (p q : Sentence) (e : Env F) :
    (change p q).holds (ops F) e ↔ p.holds (ops F) e ≠ q.holds (ops F) e := by
  simp only [change,neg,both,ne_eq,eq_iff_iff]
  grind

private theorem depth2 (p : Sentence) (e : Env F) (x y : F) :
    (atDepth 0 2 p).holds (ops F) (withOne y (withOne x e)) ↔ line e p y := by
  unfold atDepth line
  apply Subst.holds
  intro l i j
  cases l with
  | zero => rfl
  | succ l => simp [Term.eval,Nat.add_comm,withOne,extend]

private theorem depth3 (p : Sentence) (e : Env F) (x z y : F) :
    ((atDepth 0 3 p).holds (ops F) (withOne y (withOne z (withOne x e))) ↔ line e p y) ∧
    ((atDepth 1 3 p).holds (ops F) (withOne y (withOne z (withOne x e))) ↔ line e p z) := by
  unfold atDepth line
  constructor <;> apply Subst.holds <;> intro l i j <;> cases l
  all_goals first | rfl | simp [Term.eval,Nat.add_comm,withOne,extend]

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F]

private theorem le01 (e : Env F) (x y : F) :
    (leq 0 1).holds (ops F) (withOne y (withOne x e)) ↔ y ≤ x := not_lt

private theorem le10 (e : Env F) (x y : F) :
    (leq 1 0).holds (ops F) (withOne y (withOne x e)) ↔ x ≤ y := not_lt

theorem reached_iff (e : Env F) (p : Sentence) (x : F) (k : Nat) :
    line e (reached p k) x ↔ Reaches (line e p) k x := by
  induction k generalizing x with
  | zero => exact iff_of_true rfl trivial
  | succ k ih =>
    change (reached p (k+1)).holds _ _ ↔ _
    simp only [reached,one,both,le01,change_iff,(depth3 _ _ _ _ _).1,(depth3 _ _ _ _ _).2,
      ih,Reaches]
    constructor
    · rintro ⟨z,h,y,l,d,b⟩
      exact ⟨y,z,l,h,d,b⟩
    rintro ⟨y,z,l,h,d,b⟩
    exact ⟨z,h,y,l,d,b⟩

theorem component_iff (e : Env F) (p : Sentence) (x : F) (k : Nat) :
    line e (component p k) x ↔ line e p x ∧ Reaches (line e p) k x ∧
      ¬ Reaches (line e p) (k+1) x :=
  and_congr Iff.rfl (and_congr (reached_iff e p x k) (not_congr (reached_iff e p x (k+1))))

theorem lower_iff (e : Env F) (q : Sentence) (x : F) :
    line e (lower q) x ↔ ¬∃ y, y ≤ x ∧ line e q y := by
  change (lower q).holds _ _ ↔ _
  simp only [lower,neg,one,both,le01,depth2]

theorem upper_iff (e : Env F) (q : Sentence) (x : F) :
    line e (upper q) x ↔ ∃ y, x ≤ y ∧ line e q y := by
  change (upper q).holds _ _ ↔ _
  simp only [upper,one,both,le10,depth2]

theorem between (e : Env F) (p : Sentence) (k : Nat) (x : F) :
    line e (component p k) x ↔
    line e (upper (component p k)) x ∧ ¬line e (lower (component p k)) x := by
  rw [upper_iff,lower_iff,Classical.not_not]
  constructor
  · exact fun h => ⟨⟨x,le_refl _,h⟩,x,le_refl _,h⟩
  rintro ⟨⟨z,xz,hz⟩,y,yx,hy⟩
  obtain ⟨_,_,hi⟩ := (component_iff e p z k).mp hz
  obtain ⟨py,lo,_⟩ := (component_iff e p y k).mp hy
  refine (component_iff e p x k).mpr ⟨?_,reaches_mono _ _ yx lo,fun h =>
    hi (reaches_mono _ _ xz h)⟩
  exact Classical.byContradiction fun t => hi ⟨y,x,yx,xz,fun eq => t (eq ▸ py),lo⟩

variable [Lean.Grind.OrderedRing F]

theorem variation (iv : P.IVT F) (e : Env F) (p : Sentence) :
    Limited (count p) (line e p) := by
  apply (tree iv e (compile p)).map
  intro x y h
  have t (u : F) :
      Tree.run (ringOps F).toGround (adj e u) (compile p) = true ↔ line e p u :=
    compile_iff (P.library iv).laws _ p
  exact propext ((t x).symm.trans ((Iff.of_eq (congrArg (· = true) h)).trans (t y)))

theorem cover (iv : P.IVT F) (e : Env F) (p : Sentence) (x : F) :
    line e p x ↔ ∃ k, k ≤ count p ∧
      line e (upper (component p k)) x ∧ ¬line e (lower (component p k)) x := by
  simp only [← between,component_iff]
  constructor
  · intro h
    have last (n : Nat) : ∃ k, k ≤ n ∧ Reaches (line e p) k x ∧
        (k = n ∨ ¬Reaches (line e p) (k+1) x) := by
      induction n with
      | zero => exact ⟨0,Nat.le_refl _,trivial,.inl rfl⟩
      | succ n ih =>
        by_cases u : Reaches (line e p) (n+1) x
        · exact ⟨_,Nat.le_refl _,u,.inl rfl⟩
        obtain ⟨k,hk,v,t⟩ := ih
        exact ⟨k,by omega,v,.inr (t.elim (fun eq => eq.symm ▸ u) id)⟩
    obtain ⟨k,m,r,v⟩ := last (count p)
    exact ⟨k,m,h,r,v.elim (fun eq a => by have := (variation iv e p).bound a; omega) id⟩
  exact fun ⟨_,_,q,_,_⟩ => q

end EH26.Frame.Pure46
