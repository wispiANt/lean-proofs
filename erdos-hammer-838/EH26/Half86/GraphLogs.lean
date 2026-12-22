module

public import EH26.Half86.GraphEnt

/-! Brackets for −x log₂ x at x = q/D by two comparisons of natural powers. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH25.Opt.Log

theorem mul_pow' (x y : Rat) (p : Nat) : (x*y)^p = x^p*y^p := by
  induction p with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ p ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem cast_pow (a p : Nat) : ((a^p : Nat) : Rat) = (a:Rat)^p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]

theorem one_pow' (p : Nat) : (1:Rat)^p = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Rat.pow_succ, ih]; decide +kernel

theorem le_div {a b c : Rat} (hc : 0 < c) (h : a*c ≤ b) : a ≤ b/c := by
  apply Rat.le_of_mul_le_mul_right _ hc
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)]

theorem div_le {a b c : Rat} (hc : 0 < c) (h : b ≤ a*c) : b/c ≤ a := by
  apply Rat.le_of_mul_le_mul_right _ hc
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)]

section
variable {q D p v : Nat}

theorem scale_pow (hD : 0 < D) : ((q:Rat)/D)^p * ((D^p*2^v : Nat) : Rat) = ((q^p*2^v : Nat) : Rat) ∧
    (1/2:Rat)^v * ((D^p*2^v : Nat) : Rat) = ((D^p : Nat) : Rat) := by
  have hD' : (D:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hD)
  have a : ((q:Rat)/D)^p * (D:Rat)^p = (q:Rat)^p := by rw [← mul_pow', Rat.div_mul_cancel hD']
  have b : (1/2:Rat)^v * (2:Rat)^v = 1 := by
    rw [← mul_pow', show (1/2:Rat)*2 = 1 by decide +kernel, one_pow']
  simp only [Rat.natCast_mul, cast_pow]
  rw [show ((2:Nat):Rat) = 2 from rfl]
  constructor
  · rw [← a]; grind
  · rw [show (1/2:Rat)^v*((D:Rat)^p*2^v) = (D:Rat)^p*((1/2:Rat)^v*2^v) by grind, b, Rat.mul_one]

theorem atom_unit (q0 : 0 < q) (hq : q ≤ D) : 0 < (q:Rat)/D ∧ (q:Rat)/D ≤ 1 := by
  have hD : (0:Rat) < D := Rat.natCast_pos.mpr (by omega)
  refine ⟨(Rat.lt_div_iff hD).mpr ?_, div_le hD ?_⟩
  · rw [Rat.zero_mul]; exact Rat.natCast_pos.mpr q0
  · rw [Rat.one_mul]; exact Rat.natCast_le_natCast.mpr hq

theorem radius_mul (n : Nat) : (n:Rat)*radius n ≤ 10 := by
  have h : (0:Rat) < ((n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have e : radius n * ((n+1 : Nat) : Rat) = 10 := Rat.div_mul_cancel (Rat.ne_of_gt h)
  have := Rat.le_of_lt (radius_pos n)
  rw [Rat.natCast_add] at e
  have : radius n * (n:Rat) + radius n * ((1:Nat):Rat) = 10 := by rw [← Rat.mul_add]; exact e
  have : ((1:Nat):Rat) = 1 := rfl
  grind

variable (q0 : 0 < q) (hq : q ≤ D) (p0 : 0 < p)
include q0 hq p0

theorem atom_upper (h : D^p ≤ q^p*2^v) :
    Below (fun n => atom n ((q:Rat)/D)) (fun _ => (v:Rat)*((q:Rat)/D)/p) := by
  have u := atom_unit q0 hq
  have pp : (0:Rat) < p := Rat.natCast_pos.mpr p0
  have hP : (0:Rat) < ((D^p*2^v : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)))
  have c : (1/2:Rat)^v ≤ ((q:Rat)/D)^p := by
    apply Rat.le_of_mul_le_mul_right _ hP
    rw [(scale_pow (by omega)).1, (scale_pow (q:=q) (by omega)).2]
    exact Rat.natCast_le_natCast.mpr h
  refine ⟨10, fun n hn => ?_⟩
  have b := (binary u.1 u.2 p v n hn).2 c
  have r := radius_mul n
  have t : atom n ((q:Rat)/D) - radius n ≤ (v:Rat)*((q:Rat)/D)/p :=
    le_div pp (by grind)
  have := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=n))
  grind

theorem atom_lower (h : q^p*2^v ≤ D^p) :
    Below (fun _ => (v:Rat)*((q:Rat)/D)/p) (fun n => atom n ((q:Rat)/D)) := by
  have u := atom_unit q0 hq
  have pp : (0:Rat) < p := Rat.natCast_pos.mpr p0
  have hP : (0:Rat) < ((D^p*2^v : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)))
  have c : ((q:Rat)/D)^p ≤ (1/2:Rat)^v := by
    apply Rat.le_of_mul_le_mul_right _ hP
    rw [(scale_pow (by omega)).1, (scale_pow (q:=q) (by omega)).2]
    exact Rat.natCast_le_natCast.mpr h
  refine ⟨10, fun n hn => ?_⟩
  have b := (binary u.1 u.2 p v n hn).1 c
  have r := radius_mul n
  have t : (v:Rat)*((q:Rat)/D)/p ≤ atom n ((q:Rat)/D) + radius n :=
    div_le pp (by grind)
  have := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=n))
  grind
end

/-- One claim v = ⌈p·log₂(D/q)⌉ gives both brackets. -/
theorem atom_bracket {q D p v : Nat} (q0 : 0 < q) (hq : q ≤ D) (p0 : 0 < p) (h : D^p ≤ q^p*2^v)
    (h' : q^p*2^v ≤ 2*D^p) :
    Below (fun n => atom n ((q:Rat)/D)) (fun _ => (v:Rat)*((q:Rat)/D)/p) ∧
      Below (fun _ => ((v-1 : Nat):Rat)*((q:Rat)/D)/p) (fun n => atom n ((q:Rat)/D)) := by
  refine ⟨atom_upper q0 hq p0 h, atom_lower q0 hq p0 ?_⟩
  cases v with
  | zero => simpa using Nat.pow_le_pow_left hq p
  | succ v =>
    rw [Nat.add_sub_cancel]
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h'
    omega

end Half
