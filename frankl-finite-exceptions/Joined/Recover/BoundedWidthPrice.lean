module

public import Joined.Recover.BoundedWidthWitness
public import Joined.Recover.SectionGrid

@[expose] public section

open Finset Diffuse

namespace Window.Recover

/-- End scores used in Proposition 7.1, with the last grid point carrying
the middle buffer. -/
noncomputable def leftEndScore (a : Parameters) (X : Row a.n) (B : ℕ) (H : ℝ) (j : ℕ) : ℝ :=
  a.lam+(Window.prefixCount (endCut a.r B j) X : ℝ)-(endCut a.r B j : ℝ)/a.r-
    (if j = B^2 then H else 0)

noncomputable def rightEndScore (a : Parameters) (X : Row a.n) (B : ℕ) (H : ℝ) (j : ℕ) : ℝ :=
  a.lam-((X.card : ℝ)-Window.prefixCount (a.n-endCut a.r B j) X)+(endCut a.r B j : ℝ)/a.r-
    (if j = B^2 then H else 0)

set_option maxHeartbeats 900000 in
theorem bounded_width_priced_witness (a : Parameters) (D : Family a.n) (ha : a.Valid)
    (hu : 0 ≤ a.u) (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D)
    {B : ℕ} (hB : 0 < B) (hGap : (a.r : ℝ)/B+1 < a.r*(2/(B : ℝ)))
    (hn : 2*(B*a.r) ≤ a.n) {H₀ H₁ : ℝ} (hH : H₀ < H₁) (hH₁ : 0 ≤ H₁)
    (hL : ∀ j ≤ B^2, (a.r : ℝ)*(2/(B : ℝ)) < ∑ i, leftEndScore a (X i) B H₁ j)
    (hR : ∀ j ≤ B^2, (a.r : ℝ)*(2/(B : ℝ)) < ∑ i, rightEndScore a (X i) B H₁ j)
    (hMiddle : ∀ v, B*a.r ≤ v → v ≤ a.n-B*a.r → ∃ q ∈ Set.Icc (0 : ℝ) 1,
      (1-q)*witnessExcess a X (B*a.r)+q*witnessExcess a X (a.n-B*a.r)-
        (a.r : ℝ)*H₀ ≤ witnessExcess a X v) : False := by
  have hr : 0 < a.r := (by decide : 0 < 3).trans_le ha.1
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hS : 0 < (a.r : ℝ)*(2/(B : ℝ)) := by positivity
  let gap := (a.r : ℝ)/B+1
  have hcut (j : ℕ) (hj : j ≤ B^2) : endCut a.r B j ≤ B*a.r := by
    rw [← endCut_last (r := a.r) hB]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hj)
  have hEL (j : ℕ) : witnessExcess a X (endCut a.r B j) =
      (∑ i, leftEndScore a (X i) B H₁ j)+(a.r : ℝ)*(if j = B^2 then H₁ else 0) := by
    unfold witnessExcess leftEndScore
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Parameters.lam]
    field_simp [hr'.ne'] <;> ring
  have hER (j : ℕ) (hj : j ≤ B^2) : witnessExcess a X (a.n-endCut a.r B j) =
      (∑ i, rightEndScore a (X i) B H₁ j)+(a.r : ℝ)*(if j = B^2 then H₁ else 0)+(a.u : ℝ) := by
    have hc : endCut a.r B j ≤ a.n := (hcut j hj).trans (by omega)
    unfold witnessExcess rightEndScore
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [fun i => hAdm.1 (X i) (hX i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Parameters.lam,Parameters.u,Nat.cast_sub hc]
    push_cast
    field_simp [hr'.ne'] <;> ring
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hd (j : ℕ) : 0 ≤ (if j = B^2 then H₁ else 0) := by split_ifs <;> simp [hH₁]
  refine bounded_width_witness_obstruction a D hShift hAdm X hX (gap := gap) hH hr ?_ ?_ ?_ ?_ hMiddle
  · intro v hv
    obtain ⟨j,hj,hjv,hwidth⟩ := endCut_left_bracket hr hB hv
    refine ⟨endCut a.r B j,hjv,hwidth,?_⟩
    rw [hEL]
    linarith only [hL j hj,hGap,mul_nonneg hr'.le (hd j)]
  · intro v hv hvn
    have hy : a.n-v ≤ B*a.r := by omega
    obtain ⟨j,hj,hvj,hwidth⟩ := endCut_right_bracket hr hB hy
    have hJ := hcut j hj
    have hnJ : endCut a.r B j ≤ a.n := by omega
    refine ⟨a.n-endCut a.r B j,by omega,?_,?_⟩
    · rw [Nat.cast_sub hnJ]
      rw [Nat.cast_sub hvn] at hwidth
      dsimp [gap]
      linarith only [hwidth]
    · rw [hER j hj]
      linarith only [hR j hj,hGap,mul_nonneg hr'.le (hd j),hu']
  · rw [← endCut_last (r := a.r) hB,hEL,if_pos rfl]
    linarith only [hL _ le_rfl,hS]
  · rw [← endCut_last (r := a.r) hB,hER _ le_rfl,if_pos rfl]
    linarith only [hR _ le_rfl,hS,hu']

end Window.Recover
