module

public import GeneralPosition.Credit
public import GeneralPosition.Far

@[expose] public section

open Finset
namespace Cascade.Far
noncomputable section

def growth (c : ℕ) := 1.03*root c

theorem growth_one {c : ℕ} (hc : 24 ≤ c) : 1 ≤ growth c := by
  unfold growth
  linarith [root_one (show 1 ≤ c by omega)]

theorem price_gain {c : ℕ} (hc : 24 ≤ c) :
    growth c ≤ (↑(c-6):ℝ)*↑(c-6-1)*tau c := by
  have hh : (24:ℝ) ≤ c := by exact_mod_cast hc
  have hd : 0 < (c:ℝ)-7 := by linarith
  have := root_one (show 1 ≤ c by omega)
  rw [show c-6-1 = c-7 by omega,Nat.cast_sub (by omega : 6 ≤ c),
    Nat.cast_sub (by omega : 7 ≤ c)]
  unfold growth tau
  push_cast
  field_simp
  linarith

theorem gain_next {D E x : ℝ} (hD : 0 ≤ D) (he : 1 ≤ E) (hx : 0 ≤ x)
    (j : ℕ) (h : D ≤ x*E^(2^(j+1)-1 : ℕ)) :
    D ≤ Real.sqrt (E*D*x)*E^(2^j-1 : ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
  have hh := mul_le_mul_of_nonneg_left h hD
  rw [show (2^(j+1)-1 : ℕ) = (2^j-1)*2+1 by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega,pow_succ E] at hh
  linarith only [hh]

end
end Cascade.Far

namespace Cascade.Failure
open Far Scalar
variable {d r k c : ℕ} {f : Failure d r k}
    {J : Finset (Fin r)} {Y : Finset (Point d)} {L : Family d r}
    {t x m u : ℝ}

theorem amplify (hc : 24 ≤ c) (ht : t = tau c*transverse f.X f.x)
    (ht' : 0 ≤ t) (hl : f.Lists J Y L) (hg : Y ⊆ f.X) (hf : f.Floor J Y c)
    (hj : c*J.card ≤ transverse f.X f.x)
    (n : ℕ) (hn : 1 ≤ n) (hu0 : t ≤ u) (hs : f.Credit c u m (x*t)) (hx : 0 ≤ x)
    (hu : u+n ≤ (J.card:ℝ)) (hm : m+n*(transverse f.X f.x:ℝ)/8 ≤ (spare J Y L).card)
    (hb : (transverse f.X f.x:ℝ) ≤ x*growth c^(2^n-1 : ℕ)) : False := by
  induction n generalizing x m u with
  | zero => omega
  | succ j ih =>
    let D : ℝ := transverse f.X f.x
    have hd : 0 ≤ D := Nat.cast_nonneg _
    let y := Real.sqrt (growth c*D*x)
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    have he := growth_one hc
    have hz := gain_next hd he hx j hb
    have hprice : Price (transverse f.X f.x) c (c-6) (x*t) (D/8) := by
      have h := flat (D := transverse f.X f.x) (c := c) (k := c-6)
        (by omega) (by omega) (x*t)
      rw [show c+2-(c-6) = 8 by omega] at h
      simpa only [Nat.cast_ofNat] using h
    have hpaid : f.Paid c (u+1) (m+D/8) y := by
      apply hs.spend (by omega) (by positivity) hprice
      unfold y
      rw [Real.sq_sqrt (by positivity),ht]
      have hh := mul_le_mul_of_nonneg_right (price_gain hc) (mul_nonneg hd hx)
      unfold D at *
      linarith only [hh]
    push_cast at hu hm
    by_cases h0 : j = 0
    · subst j
      simp only [Nat.cast_zero,zero_add,one_mul] at hu hm
      simp only [pow_zero,tsub_self,pow_zero,mul_one] at hz
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hu
        linarith)
      obtain ⟨S,hS⟩ := hl.edge i hi
      exact (hpaid hl hg hf hu hj hm i hi S hS).2.not_ge hz
    have htu : t ≤ u+1 := by linarith
    have hnew : f.Credit c (u+1) (m+D/8) (t*y) := hpaid.earn hy htu
    rw [mul_comm t y] at hnew
    exact ih (by omega) htu hnew hy (by linarith) (by unfold D;linarith) hz

end Cascade.Failure
