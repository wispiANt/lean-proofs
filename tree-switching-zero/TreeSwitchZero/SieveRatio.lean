module

public import TreeSwitchZero.ScoreTest

@[expose] public section


/-! The cubic X³ − X² − 2X + 1 has integer value 4591 at 17. Hence
a compulsory cubic forces a modular cross-product identity for the two
scores at a join. The ratio key uses the linear form u + 70 v as denominator.
An inverse is always checked, with an exceptional bucket on failure. -/
namespace TreeSwitchZero.Enumeration
open Classification Shape

def inverseGuess (x : ℤ) : ℤ :=
  let a := x % 4591
  let b := a ^ 17 % 4591
  let c := b ^ 3 % 4591
  let d := c ^ 10 % 4591
  (d ^ 8 * c ^ 9 * a ^ 50) % 4591

def ratio (x y : ℤ) : ℕ :=
  let z := x + 70*y
  let u := inverseGuess z
  if z*u % 4591 = 1 then (y*u % 4591).toNat else 4591

theorem ratio_eq {x y r s : ℤ} (h : 4591 ∣ x*s - y*r)
    (hl : ratio x y ≠ 4591) (hr : ratio r s ≠ 4591) : ratio x y = ratio r s := by
  unfold ratio at *
  dsimp only at *
  split at hl <;> rename_i l
  · split at hr <;> rename_i k
    · rw [ite_eq_left l, ite_eq_left k]
      let u := inverseGuess (x + 70*y)
      let v := inverseGuess (r + 70*s)
      change ((x + 70*y)*u) % 4591 = 1 at l
      change ((r + 70*s)*v) % 4591 = 1 at k
      have l' : 4591 ∣ (x + 70*y)*u - 1 := by omega
      have k' : 4591 ∣ (r + 70*s)*v - 1 := by omega
      have d : 4591 ∣ y*u - s*v := by
        have d' := dvd_sub (dvd_sub (dvd_mul_of_dvd_left l' (s*v))
          (dvd_mul_of_dvd_left k' (y*u))) (dvd_mul_of_dvd_left h (u*v))
        convert d' using 1
        ring
      change (y*u % 4591).toNat = (s*v % 4591).toNat
      omega
    · contradiction
  · contradiction

def lkey (x : ℤ) (t : Shape) := let a := score x t; ratio a.1 a.2
def rkey (x : ℤ) (t : Shape) := let a := score x t; ratio a.2 a.1

theorem keys {x : ℤ} {a b : Shape} (p : (4591 : ℤ) ∣ (score x (fork a b)).1)
    (hl : lkey x a ≠ 4591) (hr : rkey x b ≠ 4591) : lkey x a = rkey x b :=
  ratio_eq p hl hr

end TreeSwitchZero.Enumeration
