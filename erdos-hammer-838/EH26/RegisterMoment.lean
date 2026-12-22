module

public import EH26.RegisterMake

/-! The old leaf moment. A second application of AM-GM
bounds the expected largest charge without choosing real logarithms. -/

@[expose] public section
namespace EH26.Registers.Process
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X : Type}

theorem moment (ts : List (Test X)) (xs : List X) (h : 0 < xs.length) :
    (empirical xs h).mean (fun x => (odds ts xs h x)⁻¹) =
    (compile ts xs h).trees.mean (fun T => (T.atoms.length:Rat)) := by
  rw [← compiled ts,← marginal]
  apply congr_mean
  intro T ht
  rw [Law.mean,sum_total,total_eq _ _ (fun _ => 1),total_const,Rat.mul_one]
  rintro ⟨x,w⟩ hw
  have e := (leaf _ _ _ ht hw).2
  change w * (odds ts xs h x)⁻¹ = 1
  rw [← e,Rat.mul_inv_cancel _ (Rat.ne_of_gt (T.positive _ hw))]

theorem odds_pos (ts : List (Test X)) (xs : List X) (h : 0 < xs.length) (x : X) :
    0 < odds ts xs h x := by
  induction ts generalizing xs with
  | nil => exact show (0:Rat) < 1 by decide
  | cons t ts ih =>
    rw [odds]
    dsimp only
    split
    · rename_i hl
      split
      · rename_i hr
        split
        · apply Rat.mul_pos _ (ih _ hl)
          split
          · exact Coin.left _
          · decide
        · apply Rat.mul_pos _ (ih _ hr)
          split
          · exact Coin.right _
          · decide
      · exact ih _ hl
    · exact ih _ h

theorem moment_bound (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    {B : Nat} (few : ∀ T, Occurs (compile ts xs h).trees T → T.atoms.length ≤ B) :
    total xs (fun x => (odds ts xs h x)⁻¹) ≤ (xs.length:Rat)*B := by
  have t := moment ts xs h
  have m := mono (compile ts xs h).trees (f:=fun T => (T.atoms.length:Rat)) (g:=fun _ => (B:Rat))
    (fun T ht => Rat.natCast_le_natCast.mpr (few T ht))
  rw [Law.constant,← t,empirical_mean] at m
  have z := Rat.mul_le_mul_of_nonneg_left m (Rat.natCast_nonneg (a:=xs.length))
  rwa [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h)),
    Rat.one_mul] at z

private theorem log_mean (xs : List X) (u c e : X → Rat)
    (box : ∀ x ∈ xs, Box (u x) (c x) (e x)) (n : Nat)
    (cap : total xs (fun x => (u x)⁻¹) ≤ (xs.length:Rat)*(2:Rat)^n) :
    total xs c ≤ (xs.length:Rat)*n + total xs e := by
  have p (x : X) (hx : x ∈ xs) : 0 < u x := by obtain ⟨_,h,_⟩ := box x hx; exact h.lo
  have q := amgm xs (fun x => (u x)⁻¹) ((2:Rat)^n)
    (Rat.pow_nonneg (by decide)) (fun x hx => Rat.le_of_lt (Rat.inv_pos.mpr (p x hx))) cap
  have le := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (prod_pos xs u p))
  rw [← prod_mul,prod_eq _ _ (fun _ => 1)
    (fun x hx => Rat.inv_mul_cancel _ (Rat.ne_of_gt (p x hx))),prod_const,one_pow] at le
  have b := Rat.mul_le_mul_of_nonneg_left le
    (Rat.pow_nonneg (n:=xs.length) (Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1/2 by decide +kernel)))
  rw [Rat.mul_one,← Rat.mul_assoc,← pow_mul,← pow_mul,
    show (1/2:Rat)*2 = 1 by decide +kernel,one_pow,one_pow,Rat.one_mul] at b
  have d := ((Box.half.pow n).pow xs.length).compare (Box.product _ _ _ _ box) b
  grind

/-- The maximizer may depend on the trajectory. Only membership
in the list of bands is used in the proof. -/
theorem maximum (xs : List X) (h : 0 < xs.length) (ts : Nat → List (Test X))
    (q B n : Nat) (size : (q:Rat)*B ≤ (2:Rat)^n)
    (few : ∀ j < q, ∀ T, Occurs (compile (ts j) xs h).trees T → T.atoms.length ≤ B)
    (j : X → Nat) (member : ∀ x ∈ xs, j x < q) (c e : X → Rat)
    (box : ∀ x ∈ xs, Box (odds (ts (j x)) xs h x) (c x) (e x)) :
    total xs c ≤ (xs.length:Rat)*n + total xs e := by
  apply log_mean xs _ _ _ box
  let f (x : X) (i : Nat) := (odds (ts i) xs h x)⁻¹
  have a := total_le xs (fun x => f x (j x)) (fun x => total (List.range q) (f x))
    (fun x hx => Cutting.item_le (fun i _ =>
      Rat.le_of_lt (Rat.inv_pos.mpr (odds_pos (ts i) xs h x))) (List.mem_range.mpr (member x hx)))
  rw [total_swap] at a
  have b := total_le (List.range q) (fun i => total xs (fun x => f x i))
    (fun _ => (xs.length:Rat)*B)
    (fun i hi => moment_bound (ts i) xs h (few _ (List.mem_range.mp hi)))
  rw [total_const,List.length_range] at b
  have d := Rat.mul_le_mul_of_nonneg_left size (Rat.natCast_nonneg (a:=xs.length))
  exact Rat.le_trans a (Rat.le_trans b (by grind))

end EH26.Registers.Process
