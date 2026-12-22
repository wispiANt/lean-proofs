module

public import EH25.GeoPruning

/-!
From a retained split to a probability-of-use estimate, by an exact
integer lower bound on conditional entropy. We count observations with
conditional probability ≤ 1/2. This is evaluated before pruning.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core
variable {X A B : Type} [DecidableEq A] [DecidableEq B]

def rare (xs : List X) (a : X → A) (b : X → B) (x : X) : Bool :=
  decide (2*freq xs (pair a b) (pair a b x) ≤ freq xs a (a x))

def countRare (xs : List X) (a : X → A) (b : X → B) :=
  (xs.filter (rare xs a b)).length

/-- Sufficient evidence of a surviving split. Both child blocks had at
least k equiprobable atoms, e.g. from a retained leaf of mass ≥ k/N. -/
def Split (xs : List X) (a : X → A) (b : X → B) (k : Nat) :=
  ∃ x ∈ xs, ∃ y ∈ xs, a x = a y ∧ b x ≠ b y ∧
    (k:Rat) ≤ freq xs (pair a b) (pair a b x) ∧
    (k:Rat) ≤ freq xs (pair a b) (pair a b y)

theorem indicator (xs : List X) (p : X → Bool) :
    total xs (fun x => if p x then (1:Rat) else 0) = ((xs.filter p).length:Rat) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,ih,List.filter_cons]
    split
    · rw [List.length_cons, Rat.natCast_add]; grind
    · grind

theorem rare_ge (xs : List X) (a : X → A) (b : X → B) (x : X)
    (small : 2*freq xs (pair a b) (pair a b x) ≤ freq xs a (a x)) :
    freq xs (pair a b) (pair a b x) ≤ (countRare xs a b:Rat) := by
  unfold countRare
  rw [← indicator]
  apply total_le
  intro y _
  by_cases e : pair a b y = pair a b x
  · have h : a y = a x := congrArg Prod.fst e
    have u : rare xs a b y = true := by
      unfold rare
      rw [e,h]
      exact decide_eq_true small
    rw [if_pos e,if_pos u]
    exact Rat.le_refl
  · rw [if_neg e]
    split <;> decide

theorem Split.count {xs : List X} {a : X → A} {b : X → B} {k : Nat}
    (s : Split xs a b k) : k ≤ countRare xs a b := by
  obtain ⟨x,_,y,_,eq,ne,hx,hy⟩ := s
  have e : freq xs (pair a b) (pair a b x) + freq xs (pair a b) (pair a b y) ≤
      freq xs a (a x) := by
    unfold freq merge
    rw [← total_add]
    apply total_le
    intro z _
    simp only [pair,Prod.mk.injEq]
    split <;> split <;> split <;> grind
  apply Rat.natCast_le_natCast.mp
  by_cases t : 2*freq xs (pair a b) (pair a b x) ≤ freq xs a (a x)
  · exact Rat.le_trans hx (rare_ge xs a b x t)
  · exact Rat.le_trans hy (rare_ge xs a b y (by rw [← eq];grind))

theorem rare_bits (xs : List X) (a : X → A) (b : X → B) :
    like xs a b * (2:Rat)^(countRare xs a b) ≤ 1 := by
  let bonus := fun x => if rare xs a b x then (2:Rat) else 1
  have eq (ys : List X) : prod ys bonus = (2:Rat)^(ys.filter (rare xs a b)).length := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [prod,ih,List.filter_cons]
      unfold bonus
      split <;> simp [Rat.pow_succ] <;> grind
  have test : prod xs (fun x => prob xs a b x (b x) * bonus x) ≤ prod xs (fun _ => 1) := by
    apply prod_le
    intro x hx
    have h := freq_p xs a x hx
    have p := Rat.le_of_lt (prob_p xs a b x hx)
    have e : prob xs a b x (b x) * freq xs a (a x) = freq xs (pair a b) (pair a b x) :=
      Rat.div_mul_cancel (Rat.ne_of_gt h)
    constructor
    · exact Rat.mul_nonneg p (by unfold bonus; split <;> decide)
    · apply Rat.le_of_mul_le_mul_right _ h
      unfold bonus
      split
      · rename_i small
        have t := of_decide_eq_true small
        grind
      · have le : freq xs (pair a b) (pair a b x) ≤ freq xs a (a x) := by
          apply total_le
          intro y _
          simp only [pair, Prod.mk.injEq]
          split <;> split <;> grind
        grind
  rw [prod_mul,eq,prod_const,one_pow] at test
  exact test

variable {T : Type}

def count (ts : List T) (g : T → Nat) := (ts.map g).sum

theorem count_eq (ts : List T) (g : T → Nat) :
    (count ts g:Rat) = total ts (fun t => (g t:Rat)) := by
  induction ts with
  | nil => simp [count,total]
  | cons t ts ih =>
    unfold count at *
    rw [List.map_cons,List.sum_cons,Rat.natCast_add,ih,total]

theorem batch_bits (ts : List T) (xs : T → List X) (a : T → X → A) (b : T → X → B) :
    prod ts (fun t => like (xs t) (a t) (b t)) *
      (2:Rat)^(count ts (fun t => countRare (xs t) (a t) (b t))) ≤ 1 := by
  induction ts with
  | nil => simp [prod,count]
  | cons t ts ih =>
    have e := rare_bits (xs t) (a t) (b t)
    have z := Rat.mul_nonneg
      (Rat.le_of_lt (like_p (xs t) (a t) (b t)))
      (Rat.pow_nonneg (n:=countRare (xs t) (a t) (b t)) (show (0:Rat) ≤ 2 by decide))
    have u := mul_le ih e z (by decide)
    unfold count at *
    rw [prod,List.map_cons,List.sum_cons,pow_add]
    grind

/-- Aggregate entropy over the trees is at most 'bits', counted in
units of one population atom. Thus k times the number of trees using
the slot is at most 'bits'. -/
theorem usage (ts : List T) (xs : T → List X) (a : T → X → A) (b : T → X → B)
    (take : T → Bool) (bits k : Nat)
    (w : ∀ t ∈ ts, take t → Split (xs t) (a t) (b t) k)
    (budget : 1 ≤ prod ts (fun t => like (xs t) (a t) (b t)) * (2:Rat)^bits) :
    (k:Rat)*((ts.filter take).length:Rat) ≤ (bits:Rat) := by
  let n := count ts (fun t => countRare (xs t) (a t) (b t))
  have v : n ≤ bits := by
    apply Classical.byContradiction
    intro h
    have u := pow_inc (a:=2) (by decide) (show bits+1 ≤ n by omega)
    rw [Rat.pow_succ] at u
    have p := prod_pos ts (fun t => like (xs t) (a t) (b t)) (fun t _ => like_p _ _ _)
    have e := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt p)
    have q := batch_bits ts xs a b
    change prod ts _ * (2:Rat)^n ≤ 1 at q
    have s := Rat.le_trans e q
    rw [← Rat.mul_assoc] at s
    grind
  apply Rat.le_trans _ (Rat.natCast_le_natCast.mpr v)
  rw [← indicator, ← total_mul]
  unfold n
  rw [count_eq]
  apply total_le
  intro t ht
  split
  · rename_i e
    rw [Rat.mul_one]
    exact Rat.natCast_le_natCast.mpr (w t ht e).count
  · rw [Rat.mul_zero]
    exact Rat.natCast_nonneg

end EH25.Geo
