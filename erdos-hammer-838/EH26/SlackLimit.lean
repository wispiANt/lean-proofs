module

public import EH26.ObserveFlag

/-! Finite rational rounding in the Cauchy model. Use a single
representative per real endpoint, so every shared endpoint stays shared. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {A : Type}

def near (x : R) : Seq :=
  if x = 0 then Seq.const 0 else if x = 1 then Seq.const 1 else (R.rep x).choose

theorem repr_near (x : R) : R.ofSeq (near x) = x := by
  unfold near
  split
  · rename_i h; rw [h]; rfl
  split
  · rename_i h; rw [h]; rfl
  exact (R.rep x).choose_spec.symm

@[simp] theorem near_zero (n : Nat) : near 0 n = 0 := by rw [near,if_pos rfl]; rfl

@[simp] theorem near_one (n : Nat) : near 1 n = 1 := by
  rw [near,if_neg (show (1:R) ≠ 0 by have := R.pos_one; grind),if_pos rfl]; rfl

theorem strict {a b : R} (h : a < b) : Eventually fun n => near a n < near b n := by
  have t : R.ofSeq (near a) < R.ofSeq (near b) := by rwa [repr_near,repr_near]
  exact ((R.lt_seq ..).mp t).strict.mono fun n u => by grind

theorem weak {a b : R} (h : a ≤ b) : Eventually fun n => near a n ≤ near b n := by
  by_cases t : a = b
  · exact ⟨0,fun _ _ => by rw [t]; exact Rat.le_refl⟩
  exact (strict (show a < b by grind)).mono fun _ u => Rat.le_of_lt u

def sumR (l : List A) (f : A → R) : R := l.foldr (fun a b => f a + b) 0

def Approaches (q : Nat → Rat) (x : R) :=
  ∃ a : Seq, a.val = q ∧ R.ofSeq a = x

namespace Approaches
variable {q r : Nat → Rat} {x y : R}

theorem fixed (c : Rat) : Approaches (fun _ => c) (R.rat c) := ⟨Seq.const c,rfl,rfl⟩
theorem approx (x : R) : Approaches (near x).val x := ⟨_,rfl,repr_near x⟩

theorem add (a : Approaches q x) (b : Approaches r y) :
    Approaches (fun n => q n + r n) (x+y) := by
  obtain ⟨a,rfl,rfl⟩ := a
  obtain ⟨b,rfl,rfl⟩ := b
  exact ⟨a.add b,rfl,rfl⟩

theorem mul (a : Approaches q x) (b : Approaches r y) :
    Approaches (fun n => q n * r n) (x*y) := by
  obtain ⟨a,rfl,rfl⟩ := a
  obtain ⟨b,rfl,rfl⟩ := b
  exact ⟨a.mul b,rfl,rfl⟩

theorem sub (a : Approaches q x) (b : Approaches r y) :
    Approaches (fun n => q n - r n) (x-y) := by
  obtain ⟨a,rfl,rfl⟩ := a
  obtain ⟨b,rfl,rfl⟩ := b
  exact ⟨a.add b.neg,funext fun _ => (Rat.sub_eq_add_neg ..).symm,rfl⟩

theorem lt (a : Approaches q x) (b : Approaches r y) (h : x < y) :
    Eventually fun n => q n < r n := by
  obtain ⟨a,rfl,rfl⟩ := a
  obtain ⟨b,rfl,rfl⟩ := b
  exact ((R.lt_seq ..).mp h).strict.mono fun _ u => by grind

theorem rat_lt {a b : Rat} (p : Approaches q (R.rat a)) (h : a < b) :
    Eventually fun n => q n < b := p.lt (fixed b) ((R.lt_rat ..).mpr h)

theorem lt_rat {a b : Rat} (p : Approaches q (R.rat b)) (h : a < b) :
    Eventually fun n => a < q n := (fixed a).lt p ((R.lt_rat ..).mpr h)

theorem sum {l : List A} {f : Nat → A → Rat} {g : A → R}
    (h : ∀ a ∈ l, Approaches (fun n => f n a) (g a)) :
    Approaches (fun n => total l (f n)) (sumR l g) := by
  induction l with
  | nil => exact fixed 0
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sumRat {l : List A} {f : Nat → A → Rat} {g : A → Rat}
    (h : ∀ a ∈ l, Approaches (fun n => f n a) (R.rat (g a))) :
    Approaches (fun n => total l (f n)) (R.rat (total l g)) := by
  induction l with
  | nil => exact fixed 0
  | cons a l ih =>
    rw [total,← R.add_rat]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end Approaches

/-- Consecutive endpoints for a positive-probability path. -/
def Tiles (lo hi : A → R) : List A → R → R → Prop
  | [], a, b => a = b
  | x::xs, a, b => a = lo x ∧ Tiles lo hi xs (hi x) b

theorem Tiles.round {l : List A} {a b : R} {lo hi : A → R}
    (e : Tiles lo hi l a b) (n : Nat) :
    total l (fun x => near (hi x) n - near (lo x) n) = near b n - near a n := by
  induction l generalizing a with
  | nil => rw [Tiles] at e; rw [total,e]; grind
  | cons x l ih =>
    obtain ⟨rfl,t⟩ := e
    rw [total,ih t]; grind

end EH26.Slack
