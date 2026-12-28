module

public import Joined.WindowMerge.TripleHypercontractivity

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem normalized_joint_annihilates_mean {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (K : A → B → ℝ)
    (hμ : ∀ a, 0 < μ a) (hν : ∀ b, 0 < ν b)
    (hr : ∀ a, ∑ b, K a b = 0) (hc : ∀ b, ∑ a, K a b = 0) :
    matrixAnnihilatesMean (normalizedJoint μ ν K) (fun a => Real.sqrt (μ a)) (fun b => Real.sqrt (ν b)) := by
  have hν' (b : B) : Real.sqrt (ν b) ≠ 0 := (Real.sqrt_pos.2 (hν b)).ne'
  constructor
  · funext a
    have he (b : B) :
        normalizedJoint μ ν K a b*Real.sqrt (ν b) = K a b / Real.sqrt (μ a) := by
      unfold normalizedJoint
      field_simp [hν' b]
    simp only [matrixAct,he,← Finset.sum_div,hr,zero_div,Pi.zero_apply]
  · intro g
    rw [normalized_joint_pairing]
    have he (a : A) : unweightTest μ (fun a => Real.sqrt (μ a)) a = 1 :=
      div_self (Real.sqrt_pos.2 (hμ a)).ne'
    simp only [he,mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hc,zero_mul,Finset.sum_const_zero]

end
end WindowMerge
