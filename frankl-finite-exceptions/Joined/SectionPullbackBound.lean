module

public import Joined.SectionScoreNormalize
public import Joined.SectionWeightedScore

@[expose] public section

/-! The weighted score error on a good middle bridge, including the
change from centering at 1/r to centering on the whole slice. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

set_option maxHeartbeats 900000 in
theorem section_pullback_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M k L : ℕ} (hL : 0 < L) (hM : 2*L ≤ M)
    (X : Finset (ι ⊕ Fin M)) (hk : X.toRight.card = k)
    (ζ : ι → ℝ) (v : Vec M) (hv : Antitone v) (g : Vec M)
    (P σ r A C : ℝ) (hP : 0 < P) (hσ : 0 < σ) (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hBridge : ∀ y ≤ M,
      |centeredPrefix X.toRight ((k:ℝ)/M) y-σ*⟪prefixVec M y,g⟫| ≤
        C*(A+Real.log (2+(min y (M-y):ℕ)/r))) :
    let clip := clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩
    let w : Vec M := centerVector clip
    let c := sectionJoinedScore ζ w.ofLp P σ
    let N := (Fintype.card ι : ℝ)+M
    let m := (∑ i, ζ i)/(N*P)
    let Z := (∑ i ∈ X.toLeft, ζ i)/P-(∑ i, ζ i)/(r*P)
    |(∑ i ∈ X, (c i-m)) - (Z+⟪w,g⟫)| ≤
      (2*C*‖v‖*(A+Real.log (2+(L:ℝ)/r)+4))/(σ*Real.sqrt (L:ℝ)) +
        |(∑ i, ζ i)/P| * |1/r-(X.card:ℝ)/N| := by
  intro clip w c N m Z
  have hN : 0 < N := by
    unfold N
    exact add_pos_of_nonneg_of_pos (by positivity) (by exact_mod_cast (show 0 < M by omega))
  have hScore := section_coupled_weighted_score hL hM v hv X.toRight hk g
    σ r A C hr hA hC hBridge
  change |Window.score w.ofLp X.toRight-σ*⟪w,g⟫| ≤ _ at hScore
  have hScore' : |Window.score w.ofLp X.toRight/σ-⟪w,g⟫| ≤
      (2*C*‖v‖*(A+Real.log (2+(L:ℝ)/r)+4))/(σ*Real.sqrt (L:ℝ)) := by
    rw [show Window.score w.ofLp X.toRight/σ-⟪w,g⟫ =
      (Window.score w.ofLp X.toRight-σ*⟪w,g⟫)/σ by field_simp,
      abs_div,abs_of_pos hσ]
    exact (div_le_div_of_nonneg_right hScore hσ.le).trans_eq (by rw [div_div,mul_comm (Real.sqrt _) σ])
  have hSum : (∑ i ∈ X, c i) = (∑ i ∈ X.toLeft, ζ i)/P +
      Window.score w.ofLp X.toRight/σ := by
    have h := Finset.sum_disjSum X.toLeft X.toRight c
    rw [Finset.toLeft_disjSum_toRight] at h
    change (∑ i ∈ X, c i) = (∑ i ∈ X.toLeft, ζ i/P) + (∑ i ∈ X.toRight, w i/σ) at h
    rw [← sum_div,← sum_div] at h
    exact h
  have hcenter := section_joined_score_centering ζ w.ofLp P σ r X
    (by simpa only [Fintype.card_fin] using hN) hP hr
  simp only [Fintype.card_fin] at hcenter
  change (∑ i ∈ X, (c i-m)) - ((∑ i ∈ X, c i)-(∑ i, ζ i)/(r*P)) =
    ((∑ i, ζ i)/P)*(1/r-(X.card:ℝ)/N) at hcenter
  have hE : (∑ i ∈ X, (c i-m))-(Z+⟪w,g⟫) =
      (Window.score w.ofLp X.toRight/σ-⟪w,g⟫)+((∑ i, ζ i)/P)*(1/r-(X.card:ℝ)/N) := by
    unfold Z
    linarith only [hcenter,hSum]
  rw [hE]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add_left hScore' _)

end Diffuse
