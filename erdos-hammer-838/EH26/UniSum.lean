module

public import EH26.UniEnds
public import EH26.UniLocal

/-! Telescoping one-sided sign jumps across the distinct roots. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

section
variable {α : Type}
def sum (xs : List α) (f : α → Int) := (xs.map f).sum
theorem sum_cons (x : α) (xs : List α) (f : α → Int) :
    sum (x::xs) f = f x + sum xs f := by simp [sum]
theorem sum_add (xs : List α) (f g : α → Int) :
    sum xs f + sum xs g = sum xs (fun x => f x + g x) := by
  induction xs with
  | nil => simp [sum]
  | cons x l ih => simp only [sum_cons]; omega
theorem sum_scale (xs : List α) (c : Int) (f : α → Int) :
    sum xs (fun x => c * f x) = c * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x l ih => simp only [sum_cons,ih,Int.mul_add]
theorem sum_eq {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    sum xs f = sum xs g := by rw [sum,sum,List.map_congr_left h]
theorem sum_zero (xs : List α) (f : α → Int) (h : ∀ x ∈ xs, f x = 0) :
    sum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [sum_cons,h x List.mem_cons_self,ih (fun y t => h y (List.mem_cons_of_mem _ t)),Int.add_zero]

theorem sum_append (xs ys : List α) (f : α → Int) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs with
  | nil => simp [sum]
  | cons x l ih => rw [List.cons_append,sum_cons,ih,sum_cons,Int.add_assoc]

theorem sum_expand {xs ys : List α} {f : α → Int} (dx : xs.Nodup) (dy : ys.Nodup)
    (h : ∀ x ∈ xs, x ∈ ys) (k : ∀ x ∈ ys, x ∉ xs → f x = 0) : sum xs f = sum ys f := by
  induction xs generalizing ys with
  | nil => exact (sum_zero ys f (fun x t => k x t (by simp))).symm
  | cons x l ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (h x List.mem_cons_self)
    obtain ⟨hx,dl⟩ := List.nodup_cons.mp dx
    have d : (u ++ v).Nodup := by
      exact (List.nodup_cons.mp ((List.perm_middle (a:=x) (l₁:=u) (l₂:=v)).nodup dy)).2
    have m : x ∉ u ++ v := by
      have t := (List.perm_middle (a:=x) (l₁:=u) (l₂:=v)).nodup dy
      exact (List.nodup_cons.mp t).1
    have e : sum l f = sum (u++v) f := by
      apply ih dl d
      · intro y hy
        have := h y (List.mem_cons_of_mem _ hy)
        simp only [List.mem_append,List.mem_cons] at *
        grind
      · intro y hy t; apply k y
        · simp only [List.mem_append,List.mem_cons] at *; grind
        · intro r; cases List.mem_cons.mp r <;> grind
    rw [sum_cons,e,sum_append,sum_append,sum_cons]; omega
end

theorem sorted (xs : List F) (h : xs.Nodup) :
    ∃ ys : List F, ys.Pairwise (· < ·) ∧ ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  let cmp := fun x y : F => decide (x ≤ y)
  have d := (List.mergeSort_perm xs cmp).symm.nodup h
  have k := List.pairwise_mergeSort (le:=cmp)
    (by simp [cmp]; intros; grind) (by simp [cmp]; intros; grind) xs
  refine ⟨_,?_,d,fun _ => List.mem_mergeSort⟩
  suffices ∀ l : List F, l.Nodup → l.Pairwise (fun x y => cmp x y = true) → l.Pairwise (· < ·) from this _ d k
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro t e
    obtain ⟨u,v⟩ := List.nodup_cons.mp t
    obtain ⟨w,z⟩ := List.pairwise_cons.mp e
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_,ih v z⟩
    have le : a ≤ y := of_decide_eq_true (w y hy)
    grind

variable (iv : IVT F)
include iv

theorem telescope (p : P F) (xs : List F) (l r : F) (lr : l < r)
    (hl : p l ≠ 0) (hr : p r ≠ 0) (s : xs.Pairwise (· < ·))
    (m : ∀ x, x ∈ xs ↔ l < x ∧ x < r ∧ p x = 0) :
    sum xs (fun x => side iv false x p - side iv true x p) = sg (p r) - sg (p l) := by
  induction xs generalizing l with
  | nil =>
    have e := const_sign iv (b:=false) (x:=l) (y:=r) lr hl hr
      (fun z u v k => by have := (m z).mpr ⟨u,v,k⟩; contradiction)
    rw [e,Int.sub_self]; rfl
  | cons x xs ih =>
    obtain ⟨k,w⟩ := List.pairwise_cons.mp s
    obtain ⟨u,v,_⟩ := (m x).mp List.mem_cons_self
    have empty : ∀ y, l < y → y < x → p y ≠ 0 := by
      intro y a b e
      have := List.mem_cons.mp ((m y).mpr ⟨a,by grind,e⟩)
      cases this with
      | inl => grind
      | inr h => have := k y h; grind
    obtain ⟨y,yx,ly,hy⟩ := (side_spec iv true x p).inside (y:=l) u
    change l < y at ly; change y < x at yx
    have left := const_sign iv (b:=false) (x:=l) (y:=y) ly hl (empty _ ly yx)
      (fun z a b => empty z a (trans (b:=false) b yx))
    obtain ⟨a,xa,t⟩ := gap false x (r::xs)
    obtain ⟨z,xz,za,hz⟩ := (side_spec iv false x p).inside xa
    change x < z at xz; change z < a at za
    have zr : z < r := by
      have b : ¬r < a := t r List.mem_cons_self v
      grind
    have low : ∀ y ∈ xs, z < y := by
      intro y e
      have b : ¬y < a := t y (List.mem_cons_of_mem _ e) (k y e)
      grind
    have nz : p z ≠ 0 := by
      intro e
      have := List.mem_cons.mp ((m z).mpr ⟨by grind,zr,e⟩)
      cases this with
      | inl => grind
      | inr h => have := low z h; grind
    have tail : ∀ y, y ∈ xs ↔ z < y ∧ y < r ∧ p y = 0 := by
      intro y
      constructor
      · intro e
        exact ⟨low y e,((m y).mp (List.mem_cons_of_mem _ e)).2⟩
      · rintro ⟨b,c,d⟩
        exact (List.mem_cons.mp ((m y).mpr ⟨by grind,c,d⟩)).resolve_left (by grind)
    rw [sum_cons,ih z zr nz w tail]
    omega

end P
end EH26.Sweep.Scalar.Field.Uni
