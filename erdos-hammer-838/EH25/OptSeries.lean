module

public import Erdos838.Range

/-!
An elementary rational truncation of the binary entropy summand.
We prove Cauchy and range estimates directly on finite sums. No logarithms
or limiting operations in the executable code, even at x = 0.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838.Core

def series (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => series x n + (1-x)^(n+1) / ((n+1 : Nat) : Rat)

def norm (n : Nat) := series (1/2) n
def atom (n : Nat) (x : Rat) := x * series x n / norm n

private theorem subMul (x y z : Rat) : (x-y)*z = x*z-y*z := by grind

private theorem stepPos (n : Nat) : 0 < ((n+1 : Nat) : Rat) :=
  Rat.natCast_pos.mpr (by omega)

private theorem power (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    0 ≤ x^n ∧ x^n ≤ 1 := by
  refine ⟨Rat.pow_nonneg hx, ?_⟩
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih hx
    grind

private theorem power_change (x y : Rat) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y)
    (n : Nat) : x^n ≤ y^n ∧ y^n - x^n ≤ n*(y-x) := by
  induction n with
  | zero => simp; decide +kernel
  | succ n ih =>
    obtain ⟨hz,ho⟩ := power x hx (by grind) n
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ y by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left h hz
    have h3 := Rat.mul_le_mul_of_nonneg_left hy ((Rat.le_iff_sub_nonneg _ _).mp ih.1)
    have h4 := Rat.mul_le_mul_of_nonneg_right ho (show 0 ≤ y-x by grind)
    rw [Rat.pow_succ, Rat.pow_succ, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem series_change (x y : Rat) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y)
    (n : Nat) : series y n ≤ series x n ∧ series x n - series y n ≤ n*(y-x) := by
  induction n with
  | zero => simp [series]; decide +kernel
  | succ n ih =>
    obtain ⟨a,b⟩ := power_change (1-y) (1-x) (by grind) (by grind) (by grind) (n+1)
    have e : (1-y)^(n+1) / ((n+1 : Nat) : Rat) ≤ (1-x)^(n+1) / ((n+1 : Nat) : Rat) ∧
        (1-x)^(n+1) / ((n+1 : Nat) : Rat) - (1-y)^(n+1) / ((n+1 : Nat) : Rat) ≤ y-x := by
      constructor <;> apply Rat.le_of_mul_le_mul_right _ (stepPos n)
      · rwa [Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n)), Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n))]
      · rw [subMul, Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n)),
          Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n))]
        grind
    rw [series, series]
    rw [Rat.natCast_add, Rat.natCast_ofNat] at e ⊢
    grind

private theorem term_range (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    0 ≤ (1-x)^(n+1) / ((n+1 : Nat) : Rat) ∧ (1-x)^(n+1) / ((n+1 : Nat) : Rat) ≤ 1 := by
  obtain ⟨a,b⟩ := power (1-x) (by grind) (by grind) (n+1)
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ n+1 by omega)
  rw [Rat.natCast_ofNat] at h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (stepPos n) <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n))] <;> grind

theorem series_range (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    0 ≤ series x n ∧ series x n ≤ n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have := term_range x hx hu n
    rw [series]
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at *
    grind

/-- Multiplication by x cancels the small-x singularity. The proof uses
the geometric tail with every denominator replaced by n+1. -/
theorem tail (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) {n m : Nat} (h : n ≤ m) :
    0 ≤ x * series x m - x * series x n ∧
    (x * series x m - x * series x n) * ((n+1 : Nat) : Rat) + (1-x)^(m+1) ≤ (1-x)^(n+1) := by
  induction h with
  | refl => grind
  | @step m hm ih =>
    have hn := Rat.natCast_le_natCast.mpr (show n+1 ≤ m+1 from Nat.succ_le_succ hm)
    have ht := (term_range x hx hu m).1
    have h1 := Rat.mul_nonneg hx ht
    have h2 := Rat.mul_le_mul_of_nonneg_left hn ht
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (stepPos m))] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 hx
    rw [series, Rat.pow_succ _ (m+1)]
    grind

theorem raw_bound (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    x * series x n ≤ 1 := by
  have a := (tail x hx hu (Nat.zero_le n)).2
  have b := (power (1-x) (by grind) (by grind) (n+1)).1
  simp only [series, Nat.zero_add, Rat.natCast_ofNat, Rat.pow_one] at a
  grind

theorem norm_lower (n : Nat) (hn : 0 < n) : 1/2 ≤ norm n := by
  have e := (tail (1/2) (by decide +kernel) (by decide +kernel) (show 1 ≤ n from hn)).1
  rw [show series (1/2) 1 = 1/2 by decide +kernel] at e
  unfold norm
  apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0 : Rat) < 1/2)
  grind

theorem norm_pos (n : Nat) (hn : 0 < n) : 0 < norm n :=
  by have := norm_lower n hn; grind

theorem atom_mul (n : Nat) (hn : 0 < n) (x : Rat) :
    atom n x * norm n = x * series x n := Rat.div_mul_cancel (Rat.ne_of_gt (norm_pos n hn))

theorem atom_range (n : Nat) (hn : 0 < n) (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ atom n x ∧ atom n x ≤ 2 := by
  have a := raw_bound x hx hu n
  have b := Rat.mul_nonneg hx (series_range x hx hu n).1
  have c := norm_lower n hn
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (norm_pos n hn) <;>
    rw [atom_mul n hn] <;> grind

theorem norm_twice (n : Nat) (hn : 0 < n) : 1 ≤ 2*norm n := by
  have := norm_lower n hn
  grind

theorem atom_bound (n : Nat) (hn : 0 < n) (L : Rat) (hl : 4*(n:Rat) ≤ L) :
    AtomBound (atom n) (2*n) L 0 where
  increment x u hx hu hs := by
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (series_change x (x+u) hx hs (by grind) n).1 hx
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (series_change u (x+u) hu hs (by grind) n).1 hu
    apply Rat.le_of_mul_le_mul_right _ (norm_pos n hn)
    rw [subMul, atom_mul n hn, atom_mul n hn, atom_mul n hn]
    grind
  tangent x hx hu := by
    have a := Rat.mul_le_mul_of_nonneg_left (series_range x hx hu n).2 hx
    have b := Rat.mul_le_mul_of_nonneg_right hl hx
    have c := Rat.mul_le_mul_of_nonneg_left (norm_twice n hn)
      (Rat.mul_nonneg (show 0 ≤ L-2*n by have := Rat.natCast_nonneg (a:=n); grind) hx)
    apply Rat.le_of_mul_le_mul_right _ (norm_pos n hn)
    rw [atom_mul n hn]
    grind
  decline x y hy h hu := by
    have e := series_change y x hy hu h n
    have a := Rat.mul_le_mul_of_nonneg_right h (series_range x (by grind) hu n).1
    have b := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind)
      (show 0 ≤ series y n - series x n by grind)
    have c := Rat.mul_le_mul_of_nonneg_left (norm_twice n hn)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (show 0 ≤ x-y by grind))
    apply Rat.le_of_mul_le_mul_right _ (norm_pos n hn)
    rw [subMul, atom_mul n hn, atom_mul n hn]
    grind
  slack_nonneg := Rat.le_refl

theorem anchors (n : Nat) (hn : 0 < n) (b : Nat) (ℓ : Rat) (hl : 2*(b:Rat) ≤ ℓ) :
    Anchors (atom n) b ℓ where
  zero := by simp [atom, Rat.div_def]
  one := by
    have hz : series 1 n = 0 := by
      clear hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [series, Rat.pow_succ, ih]
        simp [Rat.div_def]; grind
    simp [atom, hz, Rat.div_def]
  uniform := by
    refine ⟨ℓ,2,by grind,fun x hx hu => ?_⟩
    have := (atom_range n hn x hx hu).2
    grind


def radius (n : Nat) := 10 / ((n+1 : Nat) : Rat)

theorem radius_pos (n : Nat) : 0 < radius n :=
  (Rat.lt_div_iff (stepPos n)).mpr (by grind)

private theorem tail_bound (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) {n m : Nat} (h : n ≤ m) :
    0 ≤ x * series x m - x * series x n ∧ x * series x m - x * series x n ≤
    1 / ((n+1 : Nat) : Rat) := by
  obtain ⟨a,b⟩ := tail x hx hu h
  have c := (power (1-x) (by grind) (by grind) (m+1)).1
  have d := (power (1-x) (by grind) (by grind) (n+1)).2
  refine ⟨a,Rat.le_of_mul_le_mul_right ?_ (stepPos n)⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (stepPos n))]
  grind

private theorem compare_atom {p q : Nat} (hp : 0 < p) (hq : 0 < q) (x : Rat)
    (hx : 0 ≤ x) (hu : x ≤ 1) (e : Rat) (he : 0 ≤ e)
    (h : x * series x p - x * series x q ≤ e)
    (k : norm q - norm p ≤ 2*e) : atom p x ≤ atom q x + 10*e := by
  obtain ⟨a,b⟩ := atom_range q hq x hx hu
  have c := Rat.mul_le_mul_of_nonneg_left k a
  have d := Rat.mul_le_mul_of_nonneg_right b he
  have l := Rat.mul_le_mul_of_nonneg_right (norm_twice p hp) he
  have f := atom_mul q hq x
  apply Rat.le_of_mul_le_mul_right _ (norm_pos p hp)
  rw [atom_mul p hp x]
  grind

/-- Includes the truncation error of the base change. -/
theorem atom_cauchy {n m : Nat} (hn : 0 < n) (hm : n ≤ m) (x : Rat)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    atom m x ≤ atom n x + radius n ∧ atom n x ≤ atom m x + radius n := by
  let e := 1 / ((n+1 : Nat) : Rat)
  have he : 0 ≤ e := Rat.le_of_lt ((Rat.lt_div_iff (stepPos n)).mpr (by grind))
  have a := tail_bound x hx hu hm
  obtain ⟨b,c⟩ := tail_bound (1/2) (by decide +kernel) (by decide +kernel) hm
  have d : norm n ≤ norm m ∧ norm m - norm n ≤ 2*e := by
    unfold norm
    constructor <;> apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0:Rat) < 1/2)
    · grind
    · rw [show 1/2*(2*e) = e from calc
        (1:Rat)/2*(2*e) = (1/2*2)*e := (Rat.mul_assoc ..).symm
        _ = e := by rw [Rat.div_mul_cancel (by decide), Rat.one_mul]]
      unfold e
      grind
  rw [show radius n = 10*e by unfold radius e; simp [Rat.div_def]]
  exact ⟨compare_atom (by omega) hn x hx hu e he a.2 (by grind),
    compare_atom hn (by omega) x hx hu e he (by unfold e at *; grind) d.2⟩

end EH25.Opt
