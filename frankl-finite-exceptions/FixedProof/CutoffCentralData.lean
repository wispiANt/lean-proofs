module

public import FixedProof.CutAtom
public import FixedProof.ThirdScales
public import FixedProof.Last.PredictB

@[expose] public section

open Finset LastTools LastClose

namespace Last

theorem Cut.central_variances {r n m d K t u : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F) :
    |vfac m (start n m d K ∩ inside n m).card - v r| ≤ 8 * η ∧
    |vfac (n - m) (start n m d K \ inside n m).card - v r| ≤ 8 * η := by
  obtain ⟨hm, hN, hmi, hNo, hi, ho, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have hd := cut.hKd
  have hdm := cut.hdm
  have mEq := cut.hm
  have hr := cut.hr
  have hK : K ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans (by omega)
  have hslice := start_mem_slice (d := d) cut.mn hK hd (by omega : d - K ≤ n - m)
  have hcard := (mem_slice.mp hslice).2
  have out : (start n m d K \ inside n m).card = d - K := by
    rw [start_sdiff, card_seg' (by omega)]
    omega
  have q0 : (0 : ℝ) ≤ 1 / r := by positivity
  have q1 : (1 : ℝ) / r ≤ 1 := by
    exact (div_le_one (by exact_mod_cast (by omega : 0 < r))).mpr
      (by exact_mod_cast (by omega : 1 ≤ r))
  rw [hcard, out]
  exact ⟨(vfac_near hK hm q0 q1 hi).trans (by linarith only [hmi, cut.η0]),
    (vfac_near (by omega) hN q0 q1 ho).trans (by linarith only [hNo, cut.η0])⟩

/-- The cut atom gives a positive lower bound in square-root units,
uniform over the widths in range III. -/
theorem original_cut_atom_lower {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T γ a : ℝ, 0 < γ ∧ 0 < a ∧
    ∀ (x : Situation r) (m K : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      η ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
      x.h * √(m : ℝ) ≤ 1 ∧ a / √(m : ℝ) ≤ weight x.n x.d m K := by
  obtain ⟨T₁, γ, γ0, atom⟩ := block_atom_at_cut hr hξ (ε := 1 / 2) (by norm_num)
  obtain ⟨T₂, scale⟩ := range_three_scales hr hξ (ε := min γ 1) (lt_min γ0 one_pos)
  have f0 := phi_pos (0 : ℝ)
  refine ⟨max T₁ T₂, γ, phi 0 / 2, γ0, by positivity, ?_⟩
  intro x m K η hT hlog hη cut
  have hs := (scale x.toData ((le_max_right _ _).trans hT) hlog cut).2
  refine ⟨hs.trans (min_le_right _ _), ?_⟩
  have W := atom x m K η ((le_max_left _ _).trans hT) hlog hη (hs.trans (min_le_left _ _)) cut
  let P := √(m : ℝ)
  let V := √((m : ℝ) * (1 - (m : ℝ) / x.n))
  let sig₀ := sig x.toData
  have Vle : V ≤ P := by
    apply Real.sqrt_le_sqrt
    have n' : (0 : ℝ) ≤ (m : ℝ) / x.n := by positivity
    nlinarith only [mul_nonneg cut.m0'.le n']
  have p0 := x.toData.p_ge
  have px : (0 : ℝ) ≤ x.p := le_trans (by positivity : (0 : ℝ) ≤ 1 / r) p0
  have p1 : x.p ≤ 1 := by
    have rInv : (1 : ℝ) / r ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
    linarith only [rInv, x.toData.p_le, cut.hhη, cut.η1]
  have sig1 : sig₀ ≤ 1 := by
    apply (Real.sqrt_le_left zero_le_one).mpr
    have nonneg := mul_nonneg px (sub_nonneg.mpr p1)
    change x.p * (1 - x.p) ≤ _
    nlinarith only [p1, sq_nonneg x.p]
  have lower := (abs_le.mp W).1
  change -(1 / 2) ≤ weight x.n x.d m K * (V * sig₀ / phi 0) - 1 at lower
  have lh : phi 0 / 2 ≤ weight x.n x.d m K * (V * sig₀) := by
    rw [← mul_div_assoc] at lower
    have h : (1 / 2 : ℝ) ≤ weight x.n x.d m K * (V * sig₀) / phi 0 := by linarith only [lower]
    have H := (le_div_iff₀ f0).mp h
    convert H using 1 <;> ring
  have upr : V * sig₀ ≤ P := (mul_le_of_le_one_right (Real.sqrt_nonneg _) sig1).trans Vle
  exact (div_le_iff₀ cut.P0).mpr (lh.trans (mul_le_mul_of_nonneg_left upr cut.W0.le))

end Last
