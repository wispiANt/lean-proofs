module

public import EH26.ParamProduct

/-! Simultaneously charge small distortions by their mean, and large
distortions by a fixed bit count plus a discounted mean likelihood. -/

@[expose] public section
namespace EH26.Param
open Erdos838.Core EH25.Geo

variable {X : Type} (xs : List X) (r : X → Rat) (b : Nat)

def flagged (x : X) := decide (1 ≤ 2*discrepancy (r x))
def fee (x : X) := 2*discrepancy (r x) + r x / (2:Rat)^b

theorem count_flagged :
    ((xs.filter (flagged r)).length:Rat) ≤ 2*total xs (fun x => discrepancy (r x)) := by
  rw [← indicator,← total_mul]
  apply total_le
  intro x _
  split
  · next h => exact of_decide_eq_true h
  exact Rat.mul_nonneg (by decide) (disc_nn _)

theorem flag_product :
    prod xs (fun x => if flagged r x then (2:Rat)^b else 1) =
      (2:Rat)^(b*(xs.filter (flagged r)).length) := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [prod,ih,List.filter_cons]
    split
    · rw [List.length_cons,Nat.mul_succ,pow_add,Rat.mul_comm]
    rw [Rat.one_mul]

theorem factor_bound {x : X} (p : 0 < r x) :
    r x ≤ (1+fee r b x)*(if flagged r x then (2:Rat)^b else 1) := by
  have g := Rat.pow_pos (n:=b) (show (0:Rat) < 2 by decide)
  have t := disc_nn (r x)
  have u : 0 ≤ 1+2*discrepancy (r x) := by grind
  have a := Rat.mul_nonneg u (Rat.le_of_lt g)
  have c := div_nn (Rat.le_of_lt p) g
  have e := Rat.div_mul_cancel (a:=r x) (Rat.ne_of_gt g)
  unfold fee
  split
  · grind
  · next h =>
    have := (dichotomy p).resolve_right fun v => h (decide_eq_true v)
    grind

theorem likelihood {W : Nat} (pos : ∀ x ∈ xs, 0 < r x)
    (cheap : (4+2*(b:Rat))*total xs (fun x => discrepancy (r x)) +
      2*(total xs r/(2:Rat)^b) ≤ W) :
    prod xs r ≤ (2:Rat)^W := by
  let M := b*(xs.filter (flagged r)).length
  have c := Rat.mul_le_mul_of_nonneg_left (count_flagged xs r) (Rat.natCast_nonneg (a:=b))
  rw [← Rat.natCast_mul] at c
  have a : 2*total xs (fee r b) + (M:Rat) ≤ W := by
    unfold fee
    simp only [total_add,total_mul,Rat.div_def,total_right] at cheap ⊢
    unfold M
    grind
  have nn (x) (hx : x ∈ xs) : 0 ≤ fee r b x := Rat.add_nonneg
    (Rat.mul_nonneg (by decide) (disc_nn _))
    (div_nn (Rat.le_of_lt (pos _ hx)) (Rat.pow_pos (by decide)))
  have le : M ≤ W := by
    apply Rat.natCast_le_natCast.mp
    have := total_nonneg xs _ nn
    grind
  have t : 2*total xs (fee r b) ≤ ((W-M:Nat):Rat) := by
    have z := Rat.natCast_add (a:=W-M) (b:=M)
    rw [Nat.sub_add_cancel le] at z
    grind
  have u := product_additive xs _ nn t
  have k := prod_le xs r _ (fun x hx => ⟨Rat.le_of_lt (pos x hx),factor_bound r b (pos x hx)⟩)
  rw [prod_mul,flag_product] at k
  apply Rat.le_trans k
  have g := Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg (n:=M)
    (show (0:Rat) ≤ 2 by decide))
  rw [← pow_add,Nat.sub_add_cancel le] at g
  exact g

end EH26.Param
