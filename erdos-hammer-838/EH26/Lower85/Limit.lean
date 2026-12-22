module

public import EH26.LaterResult
public import EH26.Lower85.Sum

/-! The constant 3/8. The extraction input is proved here. The counting
statement enters as the hypothesis `Count.Full`, proved by `Count.full`. With
k = 4m and R = 3m the bound is 3/8 - O(1/k). -/

@[expose] public section
namespace Connect
open Erdos838.Core EH25.Opt EH25.Opt.Log EH26.Extract EH26.Geo.Words.Game

/-- The extraction input holds without hypotheses. -/
theorem supplies : EH26.Joint.CheapLevels Supply :=
  EH26.Joint.supply (EH26.Joint.flexible_experiments (EH26.Slack.flexible EH26.Later.inputs))

/-- Weights min(j,R)² on stage j, all of them. -/
def capped (R j : Nat) : Rat := ((min (j+1) R : Nat) : Rat)^2

theorem capped_counts (h : Count.Full) {R : Nat} (hR : 1 ≤ R) : Counts capped R := by
  intro ι β _ A B K is bs block w y c le
  exact h c R hR le

theorem square_mono {a b : Nat} (h : a ≤ b) : ((a:Rat))^2 ≤ (b:Rat)^2 := by
  rw [← Rat.natCast_pow,← Rat.natCast_pow]
  exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left h 2)

theorem capped_nn (R j : Nat) : 0 ≤ capped R j := Rat.pow_nonneg Rat.natCast_nonneg
theorem capped_mono (R j : Nat) : capped R j ≤ capped R (j+1) := square_mono (by omega)

theorem capped_sum (R : Nat) : ∀ n : Nat,
    (R:Rat)^3 + 3 * ((n:Rat) * (R:Rat)^2) ≤ 3 * total (List.range (R+n)) (capped R) := by
  intro n
  induction n with
  | zero =>
    have cube : ∀ i : Nat, i ≤ R → (i:Rat)^3 ≤ 3 * total (List.range i) (capped R) := by
      intro i
      induction i with
      | zero => intro _; simp only [List.range_zero,total]; decide +kernel
      | succ i ih =>
        intro h
        have a := ih (by omega)
        rw [total_succ,capped,Nat.min_eq_left h,Rat.natCast_add,Rat.natCast_ofNat]
        have p := Rat.natCast_nonneg (a:=i)
        grind
    have := cube R (Nat.le_refl _)
    rw [Nat.add_zero]
    grind
  | succ n ih =>
    rw [← Nat.add_assoc,total_succ,capped,Nat.min_eq_right (by omega),Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- Remove the discount and the error of the extraction, with y ≤ 1/2 the constant. -/
theorem absorb {k : Nat} {z b y : Rat} (hk : 8 ≤ k) (hy' : 2*y ≤ 1)
    (h : 2*y - 3 * unit k ≤ 2*b) (c : b * discount k ≤ z + 2 * eta k) : y - 2 * unit k ≤ z := by
  obtain ⟨p,u⟩ := unit_bounds hk
  have i := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt p)
  have j := Rat.mul_le_mul_of_nonneg_left i (Rat.le_of_lt p)
  have d := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (slack hk).2.2.1)
  have e := Rat.mul_le_mul_of_nonneg_right hy' (Rat.le_of_lt (Rat.mul_pos p p))
  have q := Rat.mul_pos (Rat.mul_pos p p) p
  unfold discount eta at *
  grind

/-- A bound y - 2/k at arbitrarily large k gives y. -/
theorem close {y z : Rat} (hy : y ≤ 1/2) (hz : EH26.Geo.tests.aboveInf z) {s : Nat} (hs : 0 < s)
    (h : ∀ m, 100 ≤ m → Supply (s*m) z → y - 2 * unit (s*m) ≤ z) : y ≤ z := by
  apply Classical.byContradiction
  intro no
  have gap : 0 < y - z := by grind
  obtain ⟨M,_,_,big⟩ := EH25.Opt.Log.huge (y-z) 100 gap 0
  let m := M + 100
  have hm : 100 ≤ s*m := Nat.le_trans (by omega : 100 ≤ m) (Nat.le_mul_of_pos_left _ hs)
  have hM : M ≤ s*m := Nat.le_trans (by omega : M ≤ m) (Nat.le_mul_of_pos_left _ hs)
  have um := unit_mul (k:=s*m) (by omega)
  have up := (unit_bounds (k:=s*m) (by omega)).1
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hM) (Rat.le_of_lt gap)
  have fine : 100 * unit (s*m) < y - z := by
    have b := Rat.mul_lt_mul_of_pos_right (show (100:Rat) < ((s*m:Nat):Rat)*(y-z) by
      have : ((M:Nat):Rat)*(y-z) ≤ ((s*m:Nat):Rat)*(y-z) := a
      grind) up
    have t := congrArg (fun x : Rat => x * (y-z)) um
    grind
  have := h m (by omega) (supplies (s*m) hm z (by
    have : EH26.Joint.step (s*m) = 4 * unit (s*m) := by
      unfold EH26.Joint.step unit; rw [Rat.div_def,Rat.div_def]; grind
    grind) hz)
  grind

/-- Explicit form with error 2/k at k = 4m, from the extraction input at that k. -/
theorem three_eighths_at (count : Count.Full) {m : Nat} (hm : 2 ≤ m) {z : Rat}
    (s : Supply (4*m) z) : 3/8 - 2 * unit (4*m) ≤ z := by
  obtain ⟨b,h,c⟩ := bill_lower (capped_counts count (R:=3*m) (by omega)) (by omega) (by omega)
    (capped_nn _) (capped_mono _) s
  refine absorb (by omega) (by decide +kernel) ?_ c
  have sum := capped_sum (3*m) (m-1)
  rw [show 3*m+(m-1) = 4*m-1 by omega] at sum
  rw [capped,Nat.min_eq_right (by omega)] at h
  have um := unit_mul (k:=4*m) (by omega)
  have e : ((m-1:Nat):Rat) = (m:Rat) - 1 := by
    have := Rat.natCast_add (m-1) 1
    rw [show m-1+1 = m by omega,Rat.natCast_ofNat] at this
    grind
  rw [e] at sum
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at um sum h
  have mp : 0 < (m:Rat) := Rat.natCast_pos.mpr (by omega)
  have up := (unit_bounds (k:=4*m) (by omega)).1
  have low := Rat.mul_le_mul_of_nonneg_left sum (Rat.le_of_lt (Rat.mul_pos up up))
  have sq : 16 * (unit (4*m) * unit (4*m) * (m:Rat)^2) = 1 := by grind
  have sm := congrArg (fun x : Rat => (m:Rat) * x) sq
  have key : 3 - 12 * unit (4*m) ≤ 8 * b := by
    apply Rat.le_of_mul_le_mul_left (c:=(m:Rat)) _ mp
    grind
  grind

/-- **c ≥ 3/8 from the counting theorem.** -/
theorem three_eighths (count : Count.Full) (z : Rat) (hz : EH26.Geo.tests.aboveInf z) :
    3/8 ≤ z :=
  close (by decide +kernel) hz (s:=4) (by decide) fun _ hm s => three_eighths_at count (by omega) s

open EH26.Sweep.Scalar.Field.Uni in
theorem coefficient_three_eighths (count : Count.Full) :
    R.rat (3/8) ≤ EH26.Joint.coefficient :=
  EH26.Joint.coefficient_lower (three_eighths count)

end Connect
