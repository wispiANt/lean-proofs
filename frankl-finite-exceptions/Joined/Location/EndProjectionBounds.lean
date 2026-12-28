module

public import Joined.Location.EndCentralSlope
public import Joined.Location.EndCovarianceTail
public import Joined.Location.EndLikelihoodOrder

@[expose] public section

namespace Location

open Finset

/-- The finite signed covariance determined by the rank law. -/
def rankCov (S : Finset ℕ) (p W R : ℕ → ℝ) : ℝ :=
  (∑ k ∈ S, p k*(W k*R k))-(∑ k ∈ S, p k*W k)*(∑ k ∈ S, p k*R k)

/-- In a central end band, either likelihood controls the rank covariance
with the same explicit tail correction. Signs can be chosen so the test
and likelihood are increasing. -/
theorem end_projection_central {L B d i lo hi : ℕ} (hB : 0 < B) (hBL : B ≤ L)
    (hiB : 2*i ≤ B) (hd : 4*d ≤ L) (hBand : hi ≤ B-i)
    (hpBand : ∀ k, lo ≤ k → k < hi →
      4*(i:ℝ)*|(k:ℝ)-(d:ℝ)/L*B|/B+8*((d:ℝ)/L)*(i:ℝ)^2/B ≤ 1/2)
    (hkBand : ∀ k, lo ≤ k → k < hi → 4*k ≤ B)
    (S : Finset ℕ) (p W : ℕ → ℝ) (μ : ℝ) (hp : ∀ j ∈ S, 0 ≤ p j)
    (hMass : ∑ j ∈ S, p j = 1) (hW : Monotone W) (hW' : ∀ j ∈ S, 0 ≤ W j ∧ W j ≤ 1) :
    let C := Icc lo hi
    let T := (∑ j ∈ S \ C, p j*|(j:ℝ)-μ|)+
      (∑ j ∈ S \ C,p j)*(∑ j ∈ S,p j*|(j:ℝ)-μ|)
    let a := (i:ℝ)/(2*B)
    a*(rankCov S p W (fun k => k)-T) ≤
        rankCov S p W (fun k => -leftEndLikelihood L B d i (min B k)) ∧
    a*(rankCov S p W (fun k => k)-T) ≤
        rankCov S p W (fun k => rightEndLikelihood L B d i (min B k)) := by
  intro C T a
  let R₁ (k : ℕ) := -leftEndLikelihood L B d i (min B k)
  let R₂ (k : ℕ) := rightEndLikelihood L B d i (min B k)
  have h₁ : Monotone R₁ := fun u v huv =>
    neg_le_neg (left_likelihood_antitone L B d i (by omega) huv)
  have h₂ : Monotone R₂ := right_likelihood_monotone L B d i
  have hStep (k : ℕ) (hlo : lo ≤ k) (hhi : k < hi) :
      a ≤ R₁ (k+1)-R₁ k ∧ a ≤ R₂ (k+1)-R₂ k := by
    obtain ⟨hl,hr⟩ := end_likelihood_central_slope L B d i k hB hBL hiB
      (by omega) (hkBand k hlo hhi) hd (hpBand k hlo hhi)
    simp only [R₁,R₂,min_eq_right (show k ≤ B by omega),
      min_eq_right (show k+1 ≤ B by omega),neg_sub_neg]
    exact ⟨hl,hr⟩
  have hTail := rank_covariance_tail S C p W μ hp hMass hW'
  have ha : 0 ≤ a := by unfold a; positivity
  have pay (R : ℕ → ℝ) (hR : Monotone R)
      (hs : ∀ k, lo ≤ k → k < hi → a ≤ R (k+1)-R k) :
      a*(rankCov S p W (fun k => k)-T) ≤ rankCov S p W R := by
    have h := rankPairSum_end_gain S C p W R a hp hW hR fun u hu v hv huv =>
      rank_slope_telescope R a lo hi hs u v (mem_Icc.mp hu).1 huv (mem_Icc.mp hv).2
    rw [rankPairSum_eq_covariance _ _ _ _ hMass,
      rankPairSum_eq_covariance _ _ _ _ hMass] at h
    change _ ≤ 2*rankCov S p W R at h
    have h' : a*(2*(rankCov S p W (fun k => k)-T)) ≤ 2*rankCov S p W R :=
      calc
        _ = a*(2*rankCov S p W (fun k => k)-2*T) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hTail _) ha).trans h
    linarith only [h']
  exact ⟨pay R₁ h₁ (fun k hk hk' => (hStep k hk hk').1),
    pay R₂ h₂ (fun k hk hk' => (hStep k hk hk').2)⟩

end Location
