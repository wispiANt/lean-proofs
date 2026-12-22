module

public import EH25.GeoFork

/-!
Finite Shannon arguments without evaluating logarithms. Work on an
equiprobable list (repeated elements are allowed). The exponential of
the sum of the log likelihoods is a rational product. For instance,
conditional entropy in bits is −log₂(likelihood)/length.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core

variable {X : Type}

def prod (xs : List X) (f : X → Rat) : Rat :=
  match xs with
  | [] => 1
  | x :: ys => f x * prod ys f

theorem prod_mul (xs : List X) (f g : X → Rat) :
    prod xs (fun x => f x*g x) = prod xs f * prod xs g := by
  induction xs <;> simp only [prod] <;> grind

theorem prod_const (xs : List X) (a : Rat) :
    prod xs (fun _ => a) = a^xs.length := by
  induction xs with
  | nil => rw [List.length_nil,Rat.pow_zero]; rfl
  | cons x xs ih => rw [prod, ih, List.length_cons, Rat.pow_succ, Rat.mul_comm]

theorem one_pow (n : Nat) : (1:Rat)^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]

theorem prod_pos (xs : List X) (f : X → Rat) (h : ∀ x ∈ xs, 0 < f x) :
    0 < prod xs f := by
  induction xs with
  | nil => exact (show (0:Rat) < 1 by decide)
  | cons x xs ih =>
    exact Rat.mul_pos (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem prod_eq (xs : List X) (f g : X → Rat) (h : ∀ x ∈ xs, f x = g x) :
    prod xs f = prod xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [prod, prod, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem prod_le (xs : List X) (f g : X → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ g x) : prod xs f ≤ prod xs g := by
  suffices 0 ≤ prod xs f ∧ prod xs f ≤ prod xs g from this.2
  induction xs with
  | nil => exact ⟨show (0:Rat) ≤ 1 by decide,Rat.le_refl⟩
  | cons x xs ih =>
    obtain ⟨p,q⟩ := h x (by simp)
    obtain ⟨r,s⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨Rat.mul_nonneg p r, mul_le q s r (Rat.le_trans p q)⟩

theorem div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a/b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem div_p {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b :=
  Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem sq_nn (a : Rat) : 0 ≤ a*a := by
  rcases (Rat.le_total : 0 ≤ a ∨ a ≤ 0) with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind)
    grind

theorem tangent (n : Nat) (a z : Rat) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    ((n+1:Rat)*a-n*z)*z^n ≤ a^(n+1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have u := Rat.mul_le_mul_of_nonneg_left ih ha
    have v := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n:Rat)+1 from
      Rat.add_nonneg Rat.natCast_nonneg (by decide)) (Rat.pow_nonneg (n:=n) hz))
      (sq_nn (a-z))
    rw [Rat.pow_succ a (n+1), Rat.pow_succ z, Rat.natCast_add]
    grind

/-- Arithmetic-geometric mean inequality in a form usable on empty lists. -/
theorem amgm (xs : List X) (f : X → Rat) (a : Rat) (ha : 0 ≤ a)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (bound : total xs f ≤ (xs.length:Rat)*a) :
    prod xs f ≤ a^xs.length := by
  induction xs generalizing a with
  | nil => rw [List.length_nil,Rat.pow_zero]; exact Rat.le_refl
  | cons x xs ih =>
    have p := hf x (by simp)
    have q : ∀ y ∈ xs, 0 ≤ f y := fun y hy => hf y (by simp [hy])
    rw [total,List.length_cons,Rat.natCast_add] at bound
    rw [prod,List.length_cons]
    by_cases h : xs.length = 0
    · have nil : xs = [] := List.length_eq_zero_iff.mp h
      subst xs
      simp only [prod,total,List.length_nil] at *
      grind
    have hp := Rat.natCast_pos.mpr (show 0 < xs.length by omega)
    let z := total xs f / (xs.length:Rat)
    have hz : 0 ≤ z := div_nn (total_nonneg _ _ q) hp
    have eq : z * (xs.length:Rat) = total xs f := Rat.div_mul_cancel (Rat.ne_of_gt hp)
    have first := Rat.mul_le_mul_of_nonneg_left (ih z hz q (by grind)) p
    have next := Rat.mul_le_mul_of_nonneg_right
      (show f x ≤ ((xs.length:Rat)+1)*a-xs.length*z by grind)
      (Rat.pow_nonneg (n:=xs.length) hz)
    exact Rat.le_trans first (Rat.le_trans next (tangent xs.length a z ha hz))

/-- Gibbs inequality from a ratio first moment. -/
theorem gibbs (xs : List X) (p q : X → Rat)
    (hp : ∀ x ∈ xs, 0 < p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (bound : total xs (fun x => q x / p x) ≤ (xs.length:Rat)) :
    prod xs q ≤ prod xs p := by
  have a := amgm xs (fun x => q x / p x) 1 (by decide)
    (fun x hx => div_nn (hq x hx) (hp x hx)) (by simpa using bound)
  rw [one_pow] at a
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (prod_pos xs p hp))
  rw [← prod_mul, Rat.one_mul] at b
  rw [prod_eq xs _ q (fun x hx => Rat.div_mul_cancel (Rat.ne_of_gt (hp x hx)))] at b
  exact b

end EH25.Geo
