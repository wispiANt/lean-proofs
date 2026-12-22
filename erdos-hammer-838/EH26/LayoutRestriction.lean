module

public import EH26.LayoutSum

/-! Finite selection identities for the chain-law optimization. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X : Type} {xs ys : List X}

theorem item {f : X → R} (nn : ∀ i ∈ xs, 0 ≤ f i) {x} (hx : x ∈ xs) :
    f x ≤ sumR xs f := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    have n := fun y hy => nn y (List.mem_cons_of_mem i (l:=xs) hy)
    have p := nn i List.mem_cons_self
    rw [scons]
    rcases List.mem_cons.mp hx with rfl|m
    · have := snn _ _ n
      grind
    have := ih n m
    grind

theorem restricted (a : xs.Nodup) (b : ys.Nodup) (c : ys ⊆ xs) (f : X → R) :
    sumR xs (fun x => rat (bit (x ∈ ys)) * f x) = sumR ys f := by
  have e (x : X) : sumR ys (fun y => rat (bit (x = y))) = rat (bit (x ∈ ys)) := by
    rw [srat]
    by_cases h : x ∈ ys
    · rw [single b h,bit_yes h]
    have z : total ys (fun y => bit (x = y)) = total ys (fun _ => 0) :=
      total_eq _ _ _ fun y hy => bit_no (fun q => h (q ▸ hy))
    rw [z,total_const,Rat.mul_zero,bit_no h]
  simp only [← e,← sright]
  rw [swap]
  apply seq_sum
  intro y hy
  have t : (fun x => rat (bit (x = y)) * f x) = (fun x => rat (bit (y = x)) * f x) := by
    funext x
    rw [eq_comm (a:=x) (b:=y)]
  rw [t]
  exact limits (Approaches.sum (f:=fun n x => bit (y=x) * near (f x) n)
      (fun _ _ => (Approaches.fixed _).mul (Approaches.approx _)))
    (Approaches.approx (f y)) (fun n => delta a (c hy) (fun x => near (f x) n))

theorem expanded_cover {p : X → Rat} (pos : ∀ x ∈ xs, 0 < p x)
    (n : 0 < (ys.length:R)) (e : ∀ f : X → R,
      sumR ys f = (ys.length:R) * sumR xs (fun x => rat (p x) * f x)) : xs ⊆ ys := by
  intro x hx
  apply Classical.byContradiction
  intro miss
  let f := fun y => rat (bit (x=y))
  have z : sumR ys f = 0 := by
    rw [← szero ys]
    exact seq_sum _ _ _ fun y hy =>
      congrArg rat (bit_no (show x ≠ y from fun h => miss (h ▸ hy)))
  have l := item (xs:=xs) (f:=fun y => rat (p y) * f y) (by
    intro y hy
    rw [show f y = rat (bit (x=y)) from rfl,R.mul_rat]
    exact (not_congr (R.lt_rat _ 0)).mpr (Rat.not_lt.mpr
      (Rat.mul_nonneg (Rat.le_of_lt (pos y hy)) (bit_nn _)))) hx
  dsimp only [f] at l
  rw [bit_yes (rfl : x=x),show rat 1 = 1 from rfl] at l
  have h : 0 < sumR xs (fun y => rat (p y) * f y) := by
    have t : (0:R) < rat (p x) := (R.lt_rat 0 _).mpr (pos x hx)
    unfold f
    grind
  have u := R.mul_pos n h
  rw [← e,z] at u
  exact R.lt_irrefl _ u

theorem restrict_positive (q : X → R) (nn : ∀ i ∈ xs, 0 ≤ q i) (f : X → R) :
    sumR (xs.filter fun i => decide (0 < q i)) (fun i => q i * f i) =
      sumR xs (fun i => q i * f i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := nn x List.mem_cons_self
    specialize ih (fun y hy => nn y (List.mem_cons_of_mem x hy))
    rw [List.filter_cons,scons]
    split
    · rw [scons,ih]
    · rename_i e
      simp only [decide_eq_true_eq] at e
      rw [ih,show q x = 0 by grind]
      grind

end EH26.Slack.Construction
