module

public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- The upward rank rounding in §31.3 uses at most one group of grid
steps. A bounded residual change preserves the enlarged strip. -/
theorem artificial_rank_rounding
    (b z : ℤ) (hb : 0 < b) (q δ P C : ℝ)
    (hq : 2 ≤ q) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hsmall : C ≤ δ*P/(20*q))
    (R : ℤ → ℝ)
    (hstep : ∀ a h : ℤ, 0 ≤ h → |R (a+h)-R a| ≤ C*h)
    (hzlo : (b:ℝ)*δ*P/(4*q) ≤ R z)
    (hzhi : R z < (b:ℝ)*δ*P) :
    let i := (z+b-1)/b
    z ≤ b*i ∧ b*i < z+b ∧
      (b:ℝ)*δ*P/(5*q) ≤ R (b*i) ∧ R (b*i) ≤ 2*(b:ℝ)*δ*P := by
  intro i
  have hdiv := Int.ediv_mul_add_emod (z+b-1) b
  have hmod₀ := Int.emod_nonneg (z+b-1) (ne_of_gt hb)
  have hmod := Int.emod_lt_of_pos (z+b-1) hb
  have hmul : i*b = b*i := mul_comm _ _
  change i*b + (z+b-1)%b = z+b-1 at hdiv
  rw [hmul] at hdiv
  have hi₁ : z ≤ b*i := by omega
  have hi₂ : b*i < z+b := by omega
  have hres := hstep z (b*i-z) (by omega)
  rw [show z + (b*i-z) = b*i by omega] at hres
  have hcast : ((b*i-z : ℤ):ℝ) ≤ b := by exact_mod_cast (show b*i-z ≤ b by omega)
  have hcost := (mul_le_mul_of_nonneg_left hcast hC).trans
    (mul_le_mul_of_nonneg_right hsmall (by exact_mod_cast hb.le))
  have hq' : 0 < q := by linarith
  have hid : (b:ℝ)*δ*P/(4*q) - δ*P/(20*q)*(b:ℝ) = (b:ℝ)*δ*P/(5*q) := by
    field_simp
    ring
  have hupper : δ*P/(20*q)*(b:ℝ) ≤ (b:ℝ)*δ*P := by
    rw [mul_comm (δ*P/(20*q)) (b:ℝ)]
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb.le
    have hdiv : δ*P/(20*q) ≤ δ*P := div_le_self (by positivity) (by linarith)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdiv hb'
  obtain ⟨hl,hu⟩ := abs_le.mp hres
  exact ⟨hi₁,hi₂,by linarith only [hl,hcost,hid,hzlo],by linarith only [hu,hcost,hupper,hzhi]⟩

/-- Each rounded rank in §31.3 accounts for at most the number of rows
in the node. This applies to the negative ranks as well. -/
theorem artificial_rank_rounding_fiber (b i : ℤ) (hb : 0 < b) (Z : Finset ℤ) :
    (Z.filter fun z => (z+b-1)/b = i).card ≤ b.toNat := by
  have hs : (Z.filter fun z => (z+b-1)/b = i) ⊆ Icc (b*i-b+1) (b*i) := by
    intro z hz
    have he := (mem_filter.mp hz).2
    have hdiv := Int.ediv_mul_add_emod (z+b-1) b
    rw [he, mul_comm i b] at hdiv
    have hmod₀ := Int.emod_nonneg (z+b-1) (ne_of_gt hb)
    have hmod := Int.emod_lt_of_pos (z+b-1) hb
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine (card_le_card hs).trans_eq ?_
  rw [Int.card_Icc, show b*i + 1 - (b*i-b+1) = b by omega]

end
end Window.Pairs
