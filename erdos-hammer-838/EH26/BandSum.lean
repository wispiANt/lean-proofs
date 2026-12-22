module

public import EH26.BandFrame

@[expose] public section
namespace EH26.Band
open Geo.Thin

variable {α : Type}

theorem sum_le {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h _ (by simp [hy])))

theorem sum_mul (xs : List α) (n : Nat) (f : α → Nat) :
    sum xs (fun x => n * f x) = n * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [cons,cons,ih,Nat.mul_add]

theorem sum_filter {xs : List α} {p : α → Bool} (f : α → Nat) :
    sum (xs.filter p) f ≤ sum xs f := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons,cons]
    split
    · rw [cons]; omega
    · omega

def fiber (xs : List α) (c : α → Nat) (i : Nat) := xs.filter (fun x => c x == i)

theorem partition (xs : List α) (c f : α → Nat) (r : Nat) (h : ∀ x ∈ xs, c x < r) :
    sum (List.range r) (fun i => sum (fiber xs c i) f) = sum xs f := by
  induction xs with
  | nil => change sum (List.range r) (fun _ => 0) = 0; simp [const]
  | cons x xs ih =>
    have step (i) : sum (fiber (x::xs) c i) f =
        charge (some (c x)) (f x) i + sum (fiber xs c i) f := by
      simp only [fiber,List.filter_cons,beq_iff_eq,charge,Option.some.injEq]
      split <;> simp [cons]
    simp only [step,plus,ih (fun y hy => h y (by simp [hy])),cons]
    have hh := h x (by simp)
    have b := charge_bound (List.range r) (some (c x)) (f x) List.nodup_range
    have a := single (List.mem_range.mpr hh) (charge (some (c x)) (f x))
    simp only [charge,if_true] at a b ⊢
    omega

theorem bucket (xs : List α) (c f : α → Nat) (r B : Nat) (h : ∀ x ∈ xs, c x < r)
    (bound : ∀ i < r, sum (fiber xs c i) f ≤ B) : sum xs f ≤ r*B := by
  rw [← partition xs c f r h]
  have e := sum_le (xs:=List.range r) (f:=fun i => sum (fiber xs c i) f)
    (g:=fun _ => B) (fun i hi => bound i (List.mem_range.mp hi))
  rwa [const,List.length_range] at e

theorem choose (xs : List α) (c f : α → Nat) (r B : Nat) (pos : 0 < r)
    (h : ∀ x ∈ xs, c x < r) (bound : sum xs f ≤ r*B) :
    ∃ i < r, sum (fiber xs c i) f ≤ B := by
  obtain ⟨i,hi,b⟩ := pick (List.range r) (fun i => sum (fiber xs c i) f) B
    (by simpa using pos) (by rw [partition xs c f r h,List.length_range]; exact bound)
  exact ⟨i,List.mem_range.mp hi,b⟩

end EH26.Band
