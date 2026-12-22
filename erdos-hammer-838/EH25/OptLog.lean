module

public import EH25.OptSeries

/-!
The binary interpretation of the entropy truncations can be checked
without a real-number library. We compare the series directly to rational
powers. The key step is approximate additivity on products, by subdividing
an interval into n equal steps and comparing each step with its dilation.
-/

@[expose] public section
namespace EH25.Opt.Log
open Erdos838.Core

private theorem shift (n : Nat) (x y : Rat) (hx : 0 ≤ x) (h : x ≤ y) :
    (n:Rat)*x^n*(y-x) + x^n*(y-x) ≤ y^(n+1)-x^(n+1) ∧
    y^(n+1)-x^(n+1) ≤ (n:Rat)*y^n*(y-x) + y^n*(y-x) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih.1 hx
    have b := Rat.mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ y by grind)
    have c : x^(n+1) ≤ y^(n+1) := by
      have := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) hx) (show 0 ≤ y-x by grind)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) this
      grind
    have d := Rat.mul_le_mul_of_nonneg_right c (show 0 ≤ y-x by grind)
    simp only [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat] at a b d ⊢
    grind

private theorem term (n : Nat) (x y : Rat) (hx : 0 ≤ x) (h : x ≤ y) :
    let k := ((n+1 : Nat) : Rat)
    x^n*(y-x) ≤ y^(n+1)/k - x^(n+1)/k ∧
    y^(n+1)/k - x^(n+1)/k ≤ y^n*(y-x) := by
  have a := shift n x y hx h
  have hp := Rat.natCast_pos.mpr (show 0 < n+1 by omega)
  have b := Rat.div_mul_cancel (a:=y^(n+1)) (Rat.ne_of_gt hp)
  have c := Rat.div_mul_cancel (a:=x^(n+1)) (Rat.ne_of_gt hp)
  dsimp only
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at b c ⊢ <;> grind

/-- Bounds for the change of the truncated series on a positive interval. -/
theorem increment (n : Nat) (x y : Rat) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (y-x)*(1-(1-y)^n) ≤ y*(series x n - series y n) ∧
    x*(series x n - series y n) ≤ (y-x)*(1-(1-x)^n) := by
  induction n with
  | zero => simp only [series,Rat.pow_zero]; grind
  | succ n ih =>
    have t := term n (1-y) (1-x) (by grind) (by grind)
    have a := Rat.mul_le_mul_of_nonneg_left t.1 (show 0 ≤ y by grind)
    have b := Rat.mul_le_mul_of_nonneg_left t.2 hx
    rw [series,series,Rat.pow_succ _ n,Rat.pow_succ _ n]
    simp only [Rat.pow_succ] at a b ⊢
    grind

private theorem small_power (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    (n:Rat)*x*(1-x)^n ≤ 1 - (1-x)^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-x by grind)
    have b := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) (show 0 ≤ 1-x by grind)) hx
    have c : (1-x)^n ≤ 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) b
      generalize (1-x)^n = q at *
      grind
    have d := Rat.mul_le_mul_of_nonneg_right c hx
    have e := Rat.mul_nonneg b hx
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- If l ≤ x ≤ y ≤ 1, the left-endpoint estimate has error controlled by
the mesh and the truncation. Multiplicative form avoids any inverse. -/
private theorem band (n : Nat) (x y : Rat) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    let D := series x n - series y n
    x*D ≤ y-x ∧ (n:Rat)*x*(y-x) ≤ (n:Rat)*x*y*D + (y-x) := by
  obtain ⟨a,b⟩ := increment n x y hx h hy
  have c := Rat.mul_nonneg (show 0 ≤ y-x by grind) (Rat.pow_nonneg (n:=n) (show 0 ≤ 1-x by grind))
  have d := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) hx)
  have e := small_power y (by grind) hy n
  have f := Rat.pow_nonneg (n:=n) (show 0 ≤ 1-y by grind)
  have g := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) f)
  generalize (1-y)^n = q at *
  have i := Rat.mul_le_mul_of_nonneg_right (show (n:Rat)*x*q ≤ 1 by grind)
    (show 0 ≤ y-x by grind)
  grind


private theorem band_scaled (n : Nat) (x y d : Rat)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (hd : 0 < d) (hu : d ≤ 1) :
    let D := series (d*x) n - series (d*y) n
    x*D ≤ y-x ∧ (n:Rat)*d*x*(y-x) ≤ (n:Rat)*d*x*y*D + (y-x) := by
  have he := Rat.le_of_lt hd
  have a := Rat.mul_nonneg he hx
  have b := Rat.mul_le_mul_of_nonneg_left h he
  have c := Rat.mul_le_mul_of_nonneg_left hy he
  obtain ⟨i,j⟩ := band n (d*x) (d*y) a b (by grind)
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hd <;> grind

private theorem compare (n : Nat) (l x y d D E : Rat)
    (hl : 0 ≤ l) (hx : l ≤ x) (h : x ≤ y) (hd : 0 < d) (hu : d ≤ 1)
    (hs : (n:Rat)*(y-x) ≤ 1)
    (a : x*D ≤ y-x) (b : (n:Rat)*d*x*(y-x) ≤ (n:Rat)*d*x*y*E + (y-x)) :
    (n:Rat)*d*l*l*(D-E) ≤ 2*(y-x) := by
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.le_of_lt hd)
  have f := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg p (show 0 ≤ y by grind))
  have g := Rat.mul_le_mul_of_nonneg_left hs (Rat.le_of_lt hd)
  rw [Rat.mul_one] at g
  have z := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans g hu) (show 0 ≤ y-x by grind)
  have t : (n:Rat)*d*x*y*(D-E) ≤ 2*(y-x) := by grind
  rcases Rat.le_total (a:=D) (b:=E) with hv | hv
  · have := Rat.mul_le_mul_of_nonneg_left hv (Rat.mul_nonneg (Rat.mul_nonneg p hl) hl)
    grind
  · have a1 := Rat.mul_le_mul_of_nonneg_right hx hl
    have a2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hx h) (Rat.le_trans hl hx)
    have a3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a1 a2) p
    have := Rat.mul_le_mul_of_nonneg_right a3 (show 0 ≤ D-E by grind)
    grind

private theorem step (n : Nat) (l x y d : Rat)
    (hl : 0 ≤ l) (hx : l ≤ x) (h : x ≤ y) (hy : y ≤ 1) (hd : 0 < d) (hu : d ≤ 1)
    (hs : (n:Rat)*(y-x) ≤ 1) :
    let D := series x n - series y n
    let E := series (d*x) n - series (d*y) n
    (n:Rat)*d*l*l*(D-E) ≤ 2*(y-x) ∧ (n:Rat)*d*l*l*(E-D) ≤ 2*(y-x) := by
  obtain ⟨a,b⟩ := band_scaled n x y d (Rat.le_trans hl hx) h hy hd hu
  obtain ⟨c,e⟩ := band n x y (Rat.le_trans hl hx) h hy
  have i := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt hd)
  have j := Rat.mul_le_mul_of_nonneg_right hu (show 0 ≤ y-x by grind)
  exact ⟨compare n l x y d _ _ hl hx h hd hu hs c b,
    compare n l x y d _ (series x n - series y n) hl hx h hd hu hs a (by grind)⟩

private theorem walk (n : Nat) (l d h : Rat) (hl : 0 ≤ l) (hd : 0 < d) (hu : d ≤ 1)
    (hh : 0 ≤ h) (hs : (n:Rat)*h ≤ 1) (i : Nat) (hi : l+i*h ≤ 1) :
    let y := l+i*h
    let D := series l n - series y n
    let E := series (d*l) n - series (d*y) n
    (n:Rat)*d*l*l*(D-E) ≤ 2*(y-l) ∧ (n:Rat)*d*l*l*(E-D) ≤ 2*(y-l) := by
  induction i with
  | zero => simp only [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; grind
  | succ i ih =>
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at hi ⊢
    have a := Rat.mul_nonneg (Rat.natCast_nonneg (a:=i)) hh
    have b := step n l (l+i*h) (l+(i+1)*h) d hl (by grind) (by grind) hi hd hu (by grind)
    specialize ih (by grind)
    grind

private theorem unit (n : Nat) : series 1 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series, Rat.pow_succ, ih, Rat.div_def]
    grind

/-- Explicit additive error, uniform in the length of the truncation. -/
theorem product (n : Nat) (hn : 0 < n) (x y : Rat) (hx : 0 < x) (hu : x ≤ 1)
    (hy : 0 < y) (hv : y ≤ 1) :
    let a := series (x*y) n
    let b := series x n + series y n
    (n:Rat)*x*y*y*(a-b) ≤ 2 ∧ (n:Rat)*x*y*y*(b-a) ≤ 2 := by
  let h := (1-y)/(n:Rat)
  have hp := Rat.natCast_pos.mpr hn
  have w : (n:Rat)*h = 1-y := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hh : 0 ≤ h := Rat.le_of_mul_le_mul_left (by rw [w]; grind) hp
  have e := walk n y x h (Rat.le_of_lt hy) hx hu hh (by grind) n (by grind)
  simp only [show y+n*h = 1 by grind,unit,Rat.mul_one] at e
  grind

end EH25.Opt.Log
