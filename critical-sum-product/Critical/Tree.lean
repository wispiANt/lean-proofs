module
public import Critical.All
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical.Tree
variable {r n k l t : ℕ} {p : Fin r → ℝ}
abbrev Data (r : ℕ) := ∀ k, Cells r k

def combine (p : Fin r → ℝ) (y : Cells r (k+1)) : Cells r k :=
  fun i A => p i * y i (liftSet A) + (1-p i)*y i (withLast A)

def Consistent (p : Fin r → ℝ) (P : Data r) : Prop := ∀ k, P k = combine p (P (k+1))

def Ordered (y : Cells r k) : Prop :=
  (∀ i, Antitone (y i)) ∧
  ∀ i A x, x ∈ A → ∀ z, x < z → z ∉ A → y i A ≤ y i (move x z A)

structure Admissible (p : Fin r → ℝ) (t : ℕ) (P : Data r) : Prop where
  cube : P ∈ Set.Icc 0 1
  order : ∀ k, Ordered (P k)
  law : Consistent p P
  spareTest : ∀ k (A : Fin r → PointSet k), k - (univ.biUnion A).card < t →
    k+r ≤ (∑ i, (A i).card)+t → Cone p (fun i => P k i (A i))

def root (P : Data r) := ∏ i, P 0 i ∅
def fromLevel (p : Fin r → ℝ) (y : Cells r n) (k : ℕ) : Cells r k :=
  if e : n = k then e ▸ y
  else if _h : k < n then combine p (fromLevel p y (k+1))
  else match k with
    | 0 => 0
    | j+1 => fun i A => fromLevel p y j i (front 1 A)
termination_by (n-k)+(k-n)
decreasing_by all_goals omega

@[simp] theorem at_level (p : Fin r → ℝ) (y : Cells r n) : fromLevel p y n = y := by
  rw [fromLevel,dite_eq_left rfl]

theorem after_level (p : Fin r → ℝ) (y : Cells r n) (h : n ≤ k) (i) (A : PointSet (k+1)) :
    fromLevel p y (k+1) i A = fromLevel p y k i (front 1 A) := by
  rw [fromLevel,dite_eq_right (by omega),dite_eq_right (by omega)]

@[simp] theorem front_lift (A : PointSet k) : front 1 (liftSet A) = A := by
  ext i
  change i ∈ univ.filter (fun i : Fin k => i.castSucc ∈ liftSet A) ↔ _
  simp

@[simp] theorem front_last (A : PointSet k) : front 1 (withLast A) = A := by
  ext i
  change i ∈ univ.filter (fun i : Fin k => i.castSucc ∈ withLast A) ↔ _
  simp [withLast,Fin.castSucc_ne_last]

theorem from_consistent (p : Fin r → ℝ) (y : Cells r n) : Consistent p (fromLevel p y) := by
  intro k
  rcases lt_or_ge k n with h|h
  · rw [fromLevel,dite_eq_right h.ne',dite_eq_left h]
  funext i A
  simp only [combine,after_level p y h,front_lift,front_last]
  ring

theorem glue_lift (A : PointSet k) (B : PointSet l) :
    glue A (liftSet B) = liftSet (glue A B) := by
  unfold glue liftSet
  rw [map_union,map_map,map_map,map_map]
  rfl

theorem glue_last (A : PointSet k) (B : PointSet l) :
    glue A (withLast B) = withLast (glue A B) := by
  unfold withLast
  rw [← glue_lift]
  unfold glue
  rw [map_insert,union_insert]
  rfl

theorem avg_succ (p : ℝ) (f : PointSet (l+1) → ℝ) :
    avg p f = avg p (fun A => p*f (liftSet A)+(1-p)*f (withLast A)) := by
  have e := split_family (univ : Family (l+1))
  rw [show absent (univ : Family (l+1)) = univ by ext; simp,
      show present (univ : Family (l+1)) = univ by ext; simp] at e
  have dis : Disjoint ((univ : Family l).image liftSet) (univ.image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last l ∈ withLast B from mem_insert_self _ _))
  unfold avg
  rw [e,sum_union dis,sum_image lift_inj.injOn,sum_image withLast_inj.injOn,← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  simp only [atomMass,withLast,card_insert_of_notMem (last_out X)]
  simp only [liftSet,card_map,
    sub_sub_cancel,Nat.succ_sub (card_finset_fin_le X),Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

variable {P : Data r}

theorem Consistent.cond (h : Consistent p P) (l : ℕ) (i) (A : PointSet k) :
    P k i A = avg (p i) (fun B : PointSet l => P (k+l) i (glue A B)) := by
  induction l with
  | zero =>
    have e : (univ : Family 0) = {∅} := by ext X; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim _ _
    rw [avg,e,sum_singleton,show glue A (∅ : PointSet 0) = A by ext i; exact mem_left A ∅ i]
    simp [atomMass]
  | succ l ih =>
    rw [ih,avg_succ]
    apply congrArg (avg (p i))
    funext B
    rw [glue_lift,glue_last,h (k+l)]
    rfl

theorem Consistent.base (h : Consistent p P) (k : ℕ) (i) : P 0 i ∅ = avg (p i) (P k i) := by
  induction k with
  | zero => simp [avg,atomMass,show (default : PointSet 0) = ∅ from Subsingleton.elim _ _]
  | succ k ih => rw [ih,avg_succ,h k]; rfl
end Critical.Tree
