module

public import EH26.ParamRatios

/-! The likelihood discrepancy equals the conditional total variation
summed over the same occurrences. Null conditional cells are allowed. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core EH25.Geo

variable {X H : Type} [DecidableEq H] (xs : List X)

theorem posterior_total (h : X → H) (f : X → Rat) :
    total xs (fun x => posterior xs h x f) = total xs f := by
  let g := fun y x => if h y = h x then f y / freq xs h (h y) else 0
  have u (x) : posterior xs h x f = total xs (fun y => g y x) := by
    unfold posterior
    rw [Rat.div_def,← total_right]
    apply total_eq
    intro y _
    unfold g
    split
    · next t => rw [t,Rat.div_def]
    · rw [Rat.zero_mul]
  have v (y) (hy : y ∈ xs) : total xs (g y) = f y := by
    rw [← Rat.div_mul_cancel (a:=f y) (Rat.ne_of_gt (freq_p xs h y hy))]
    conv => rhs; rw [Rat.mul_comm]
    change _ = total xs (fun x => if h x = h y then 1 else 0) * _
    rw [← total_right]
    apply total_eq
    intro x _
    by_cases t : h y = h x <;> simp [g,t,Ne.symm]
  simp only [u]
  rw [total_swap]
  exact total_eq _ _ _ v

theorem posterior_cells (h : X → H) (c : X → Nat) (m : Nat)
    (small : ∀ y ∈ xs, c y < m) (g : X → Nat → Rat)
    (fixed : ∀ x y, h x = h y → g x = g y) (x : X) :
    posterior xs h x (fun y => g y (c y)) =
      total (List.range m) (fun j => prob xs h c x j * g x j) := by
  unfold posterior
  rw [← merge_total xs (List.range m) c _ List.nodup_range
    (fun y hy => List.mem_range.mpr (small y hy)),Rat.div_def,← total_right]
  apply total_eq
  intro j _
  rw [prob,Rat.div_def,Rat.mul_assoc, freq,freq,merge,merge,merge,← total_right,← total_right]
  apply total_eq
  intro y _
  by_cases a : h y = h x
  · by_cases b : c y = j <;> simp [pair,a,b,fixed y x a] <;> grind
  · simp [pair,a]

omit [DecidableEq H] in
theorem weighted {a b : Rat} (p : 0 ≤ a) (q : 0 ≤ b) :
    a * discrepancy (a/b) = max 0 (a-b) := by
  by_cases l : a = 0
  · rw [l,Rat.zero_mul]
    change 0 = if 0 ≤ (0:Rat)-b then 0-b else 0
    split <;> grind
  by_cases v : b = 0
  · rw [v,Rat.div_def,Rat.inv_zero,Rat.mul_zero,discrepancy,Rat.inv_zero,show (1:Rat)-0=1 by grind,
      show max (0:Rat) 1 = 1 from if_pos (by decide),Rat.mul_one,show a-0=a by grind]
    change a = if 0 ≤ a then a else 0
    rw [if_pos p]
  have e : a*(a/b)⁻¹ = b := by
    have n := quotient_pos (Rat.lt_of_le_of_ne p (Ne.symm l)) (Rat.lt_of_le_of_ne q (Ne.symm v))
    apply mul_cancel_p _ n
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt n),Rat.mul_one,Rat.mul_comm b,
      Rat.div_mul_cancel v]
  change a*(if 0 ≤ 1-(a/b)⁻¹ then 1-(a/b)⁻¹ else 0) =
    if 0 ≤ a-b then a-b else 0
  split
  · next h =>
    have := Rat.mul_le_mul_of_nonneg_left h p
    split <;> grind
  · next h =>
    have := Rat.mul_lt_mul_of_pos_left (Rat.not_le.mp h) (Rat.lt_of_le_of_ne p (Ne.symm l))
    split <;> grind

def variation (e : Event X) (m : Nat) (x : X) :=
  total (List.range m) fun j => max 0 (prob xs e.before e.cell x j - prob xs e.base e.cell x j)

omit [DecidableEq H] in
theorem loss_eq (e : Event X) {m : Nat} (small : ∀ x ∈ xs, e.cell x < m) :
    loss xs e = total xs (variation xs e m) := by
  let g := fun x j => discrepancy (prob xs e.before e.cell x j / prob xs e.base e.cell x j)
  have f (x y : X) (eq : e.before x = e.before y) : g x = g y := by
    have t : e.base x = e.base y := congrArg Prod.fst eq
    simp only [g,prob,eq,t]
  unfold loss
  rw [← posterior_total xs e.before]
  apply total_eq
  intro x hx
  rw [show posterior xs e.before x (fun y => discrepancy (distortion xs e y)) =
    _ from posterior_cells xs e.before e.cell m small g f x]
  exact total_eq _ _ _ fun j _ =>
    weighted (prob_nn xs e.before e.cell x hx j) (prob_nn xs e.base e.cell x hx j)

end EH26.Param
