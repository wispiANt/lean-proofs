module

public import Joined.Location.CentralRankBand

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A uniform second moment bound for rank offsets, at their actual
possibly displaced centering. -/
theorem rank_offset_second_moment_le {a : Parameters} (b : Split a) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S)
    (hn : 2 ≤ a.n) (hd : a.d ≤ a.n) (hm : b.m ≤ a.n) :
    (∑ j ∈ S, b.W j*(j:ℝ)^2) ≤ 2*a.p*b.m+(a.p*b.m-b.K)^2 := by
  let μ := a.p*b.m-b.K
  obtain ⟨h₁,h₂⟩ := rank_signed_moments b S hS (by omega) hd hm
  change (∑ j ∈ S, b.W j*(j:ℝ)) = μ at h₁
  change (∑ j ∈ S, b.W j*((j:ℝ)-μ)^2) = _ at h₂
  have h₃ := rank_weight_sum b S hS hd
  have hD :
      (∑ j ∈ S, b.W j*(j:ℝ)^2) =
        (∑ j ∈ S, b.W j*((j:ℝ)-μ)^2)+μ^2 := by
    have he :
        (∑ j ∈ S, b.W j*((j:ℝ)-μ)^2) =
          (∑ j ∈ S, b.W j*(j:ℝ)^2)-2*μ*(∑ j ∈ S, b.W j*(j:ℝ))+
            μ^2*(∑ j ∈ S, b.W j) := by
      simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h₁,h₃] at he
    linarith only [he]
  have hN : 1 < (a.n:ℝ) := by exact_mod_cast (show 1 < a.n by omega)
  have hN' : 0 < (a.n:ℝ) := zero_lt_one.trans hN
  have hp : 0 ≤ a.p := by unfold Parameters.p; positivity
  have hv₀ : 0 ≤ vfac (univ : Row a.n) a.d := by
    unfold vfac
    simp only [card_univ,Fintype.card_fin]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hd))) (by positivity)
  have hv : vfac (univ : Row a.n) a.d ≤ 2*a.p := by
    unfold vfac Parameters.p
    simp only [card_univ,Fintype.card_fin]
    have hD := Nat.cast_nonneg (α := ℝ) a.d
    have hN₂ : (2:ℝ) ≤ a.n := by exact_mod_cast hn
    rw [mul_div_mul_comm, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sub_pos.mpr hN)).2 (show (a.n:ℝ)-a.d ≤ 2*((a.n:ℝ)-1) by linarith))
      (div_nonneg hD hN'.le)
  have hb : 0 ≤ (b.m:ℝ)*(1-(b.m:ℝ)/a.n) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hN').2 (by exact_mod_cast hm)))
  have hb' : (b.m:ℝ)*(1-(b.m:ℝ)/a.n) ≤ b.m := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b.m)
      (show 0 ≤ (b.m:ℝ)/a.n by positivity)]
  rw [hD,h₂]
  exact add_le_add_left (mul_le_mul hv hb' hb (by positivity)) _

end Window.Location
