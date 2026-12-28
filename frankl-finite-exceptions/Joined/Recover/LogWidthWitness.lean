module

public import Joined.Recover.BridgeCutGeometry
public import Joined.Recover.Classes

@[expose] public section

open Finset Diffuse

namespace Window.Recover

/-- The carrier in §9(3), using the allowed error at each cut. -/
def logWidthCarrier (a : Parameters) (D : Family a.n) (σ : ℝ) (error : ℕ → ℝ) :
    Set (Vec a.n) :=
  {g | ∃ X ∈ D, ∀ j ≤ a.n,
    σ * inner ℝ (prefixVec a.n j) g - error j ≤
      (Window.prefixCount j X : ℝ) - a.p*j}

theorem logWidthCarrier_closed (a : Parameters) (D : Family a.n) (σ : ℝ)
    (error : ℕ → ℝ) : IsClosed (logWidthCarrier a D σ error) := by
  have he : logWidthCarrier a D σ error = ⋃ X ∈ (D : Set (Row a.n)), ⋂ j : ℕ,
      ⋂ _ : j ≤ a.n, {g : Vec a.n | σ * inner ℝ (prefixVec a.n j) g-error j ≤
        (Window.prefixCount j X : ℝ)-a.p*j} := by
    ext g
    simp [logWidthCarrier]
  rw [he]
  apply D.finite_toSet.isClosed_biUnion
  intro X _
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

/-- A witness cut lies strictly inside the population. -/
theorem bridge_witness_inside (a : Parameters) (D : Family a.n) (ha : a.Valid)
    (hu : 0 ≤ a.u) (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D) :
    ∃ j, 0 < j ∧ j < a.n ∧ a.t + ∑ i, Window.prefixCount j (X i) ≤ j := by
  obtain ⟨j,hj,hE⟩ := prefix_witness a D hShift hAdm X hX
  have ht := ha.2.1
  have hj₀ : 0 < j := by omega
  refine ⟨j,hj₀,lt_of_le_of_ne hj ?_,hE⟩
  intro h
  subst j
  have hN : a.n ≤ a.r*a.d := by
    unfold Parameters.u at hu
    exact_mod_cast (sub_nonneg.mp hu)
  have hC (i : Fin a.r) : Window.prefixCount a.n (X i) = a.d := by
    have he : initialSegment a.n a.n = univ := by
      ext x
      simp [initialSegment,x.isLt]
    rw [Window.prefixCount,he,inter_univ,hAdm.1 _ (hX i)]
  simp only [hC,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hE
  change a.t + a.r*a.d ≤ a.n at hE
  omega

/-- Convert the witness inequality into the directional separation
needed for the Gaussian sum bound. -/
theorem log_width_directional_witness (a : Parameters) (D : Family a.n) (ha : a.Valid)
    (hu : 0 ≤ a.u) (hShift : Shifted D) (hAdm : Admissible a D)
    {σ : ℝ} (hσ : 0 < σ) (error : ℕ → ℝ)
    (g : Fin a.r → Vec a.n) (hg : ∀ i, g i ∈ logWidthCarrier a D σ error) :
    ∃ j, 0 < j ∧ j < a.n ∧
      ((a.t : ℝ)+(a.u : ℝ)*j/a.n-(a.r : ℝ)*error j)/(σ*‖prefixVec a.n j‖)
        ≤ -(∑ i, inner ℝ (unitPrefix a.n j) (g i)) := by
  choose X hX hCuts using hg
  obtain ⟨j,hj,hjn,hE⟩ := bridge_witness_inside a D ha hu hShift hAdm X hX
  have hn : 0 < a.n := hj.trans hjn
  have hn' : (0 : ℝ) < a.n := by exact_mod_cast hn
  have hNorm := prefixVec_norm_pos hj hjn
  have hE' : (a.t : ℝ) + ∑ i, (Window.prefixCount j (X i) : ℝ) ≤ j := by exact_mod_cast hE
  have hSum := sum_le_sum (s := (univ : Finset (Fin a.r))) (fun i _ => hCuts i j hjn.le)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hSum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hEx : (a.r : ℝ)*(a.p*j) = j+(a.u : ℝ)*j/a.n := by
    rw [Parameters.p,Parameters.u]
    push_cast
    field_simp [hn'.ne']
    ring
  rw [hEx] at hSum
  refine ⟨j,hj,hjn,?_⟩
  apply (div_le_iff₀ (mul_pos hσ hNorm)).mpr
  simp only [unitPrefix,real_inner_smul_left,← mul_sum]
  have hCancel : (-(‖prefixVec a.n j‖⁻¹*∑ i, inner ℝ (prefixVec a.n j) (g i)))*
      (σ*‖prefixVec a.n j‖) = -(σ*∑ i, inner ℝ (prefixVec a.n j) (g i)) := by
    field_simp [hNorm.ne']
  rw [hCancel]
  linarith only [hE',hSum]

end Window.Recover
