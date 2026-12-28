module

public import Joined.Tree.CurvatureActualFirstWeight
public import Joined.Tree.CurvatureProjectionEnergyStep
public import Joined.Tree.CurvatureSmoothStepBudget

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Assemble the actual first smooth residual from the score and
hidden-field square and drift estimates. The score inputs are in
normalized units at the original rank of each directional step. -/
theorem curvature_first_smooth_weight :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hM : 0 < M) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d)
      (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (v : Row a.n → ℝ) (w w' : ℝ → ℝ) (P A B : ℝ) (hP : 0 < P) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (hMP : (M : ℝ) ≤ P)
      (hw : ∀ z, |w z| ≤ B*M/P) (hw' : ∀ z, |w' z| ≤ B)
      (hTaylor : ∀ z d, |w (z+d)-w z-w' z*d| ≤ (B*P/M)*d^2)
      (hLip : ∀ z d, |w (z+d)-w z| ≤ B*|d|),
    let K := ((min b.K b.g : ℕ) : ℝ)
    let R (o : ChainOrders b) (i : ℤ) := (chainOfOrders o).row i
    let Δ (i j : ℤ) (o : ChainOrders b) := v (R o j)-v (R o i)
    (∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i (i-1)) (backwardChainHistory i) o|) ≤
        A*M/(K*P) ∧ (𝔼 o : ChainOrders b, (Δ i (i-1) o)^2) ≤ A*M^2/(K*P^2)) →
    (∀ i ∈ Ico (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i (i+1)) (forwardChainHistory i) o|) ≤
        A*M/(K*P) ∧ (𝔼 o : ChainOrders b, (Δ i (i+1) o)^2) ≤ A*M^2/(K*P^2)) →
    let H := ∑' u : ℕ, (2*(u : ℝ))*(Real.sqrt (3/4))^u
    let E := A+144*H
    |centralPairMean f (fun o u t => w (v (R o.1 0))*
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o))| ≤
      (36*E*B+C*B+32*B)*(M : ℝ)^2/K + (4*B*M/P)*mergerGain f := by
  obtain ⟨K₀,C,hC,h⟩ := curvature_actual_first_weight
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hM hKM hgM hKi hgi hK₀' hSize hLo hHi v w w' P A B hP hA hB hMP hw hw' hT hL
    K R Δ hback hfor H E
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hAE : A ≤ E := by dsimp only [E]; linarith
  let D := 2*E*B*(M : ℝ)/(K*P)
  let U := 14*E*B*(M : ℝ)/K
  let F (o : ChainOrders b) (i : ℤ) := pairProjectionFieldValue f (R o i)
  have hΔm (i j : ℤ) (hist : ChainOrders b →
      (Fin b.m → Option (Fin b.m)) × (Fin b.N → Option (Fin b.N)))
      (h₁ : (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i j) hist o|) ≤ A*M/(K*P))
      (h₂ : (𝔼 o : ChainOrders b, (Δ i j o)^2) ≤ A*M^2/(K*P^2)) :
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i j) hist o|) ≤ E*M/(K*P) ∧
      (𝔼 o : ChainOrders b, (Δ i j o)^2) ≤ E*M^2/(K*P^2) :=
    ⟨h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAE hM'.le) (by positivity)),
      h₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAE (sq_nonneg _)) (by positivity))⟩
  have hBstep (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) :
      let hist := backwardChainHistory (b := b) i
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p => w (v (R p (i-1)))-w (v (R p i))) hist o|) ≤ D ∧
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p => w (v (R p (i-1)))*F p (i-1)-w (v (R p i))*F p i) hist o|) ≤ U := by
    intro hist
    have hIR := mem_Ioc.mp hi
    have hi' : |i| ≤ (M : ℤ) := abs_le.mpr ⟨hIR.1.le,hIR.2⟩
    let Q (p : ChainOrders b) := F p (i-1)-F p i
    have hQ : (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) Q hist o|) ≤ E*M/K := by
      refine (curvature_projection_history_drift f hf hm hKM hgM hKi hgi i (i-1) hi' hist
        (Or.inl ⟨rfl,rfl⟩)).trans ?_
      change 6*(M : ℝ)*(H/(K/2)) ≤ E*M/K
      apply (le_div_iff₀ hK).mpr
      rw [show 6*(M : ℝ)*(H/(K/2))*K = 12*H*M by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith) hM'.le
    have hQ₂ : (𝔼 o : ChainOrders b, (Q o)^2) ≤ E*M^2/K := by
      refine (curvature_projection_actual_step_square f hf hm hKM hgM hKi hgi i hi).trans ?_
      change 72*(M : ℝ)^2*(H/(K/2)) ≤ E*M^2/K
      apply (le_div_iff₀ hK).mpr
      rw [show 72*(M : ℝ)^2*(H/(K/2))*K = (144*H)*(M : ℝ)^2 by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith) (sq_nonneg _)
    obtain ⟨hΔ₁,hΔ₂⟩ := hΔm i (i-1) hist (hback i hi).1 (hback i hi).2
    have hMeas (p q : ChainOrders b) (he : hist p = hist q) : R p i = R q i :=
      backward_chain_history_row hm i (by omega) he
    have hh := curvature_smooth_step_budget hist (fun o => F o i) (fun o => v (R o i)) (Δ i (i-1)) Q w w'
      M P K E B hM' hP hK hMP hE hB (fun p => curvature_projection_amplitude f hf _) (fun _ => hw _)
      (fun _ => hw' _) (fun p q he =>
        ⟨congrArg (pairProjectionFieldValue f) (hMeas p q he),congrArg v (hMeas p q he)⟩) (fun _ => hT _ _) (fun _ => hL _ _) hΔ₁ hΔ₂ hQ hQ₂
    dsimp only [Δ,Q] at hh
    simp only [add_sub_cancel] at hh
    exact ⟨hh.1,by simpa only [mul_comm (w _)] using hh.2⟩
  have hFstep (i : ℤ) (hi : i ∈ Ico (-(M : ℤ)) (M : ℤ)) :
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p => w (v (R p (i+1)))-w (v (R p i))) (forwardChainHistory i) o|) ≤ D := by
    let hist := forwardChainHistory (b := b) i
    have hIR := mem_Ico.mp hi
    obtain ⟨hΔ₁,hΔ₂⟩ := hΔm i (i+1) hist (hfor i hi).1 (hfor i hi).2
    have hMeas (p q : ChainOrders b) (he : hist p = hist q) : R p i = R q i :=
      forward_chain_history_row hm i (by omega) he
    have hz : (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (fun _ => 0) hist o|) = 0 := by
      simp only [finiteHistoryAverage,mul_zero,sum_const_zero,zero_div,abs_zero,Fintype.expect_const]
    have he := curvature_smooth_step_budget hist (fun _ => 0) (fun o => v (R o i)) (Δ i (i+1)) (fun _ => 0) w w'
      M P K E B hM' hP hK hMP hE hB (fun _ => by simp) (fun _ => hw _) (fun _ => hw' _)
      (fun p q he => ⟨rfl,congrArg v (hMeas p q he)⟩) (fun _ => hT _ _) (fun _ => hL _ _) hΔ₁ hΔ₂
      (by
        change (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (fun _ => 0) hist o|) ≤ E*M/K
        rw [hz]
        positivity) (by simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),Fintype.expect_const]; positivity)
    simpa only [Δ,add_sub_cancel] using he.1
  have hmain := h f hf hm hKM hgM hKi hgi hK₀' hSize hLo hHi (w ∘ v) (B*M/P) D U
    (by positivity) (by dsimp only [D]; positivity) (by dsimp only [U]; positivity) (fun X => hw (v X))
    (fun i hi => (hBstep i hi).1) hFstep (fun i hi => (hBstep i hi).2)
  refine hmain.trans ?_
  have hclip : (M : ℝ)/P ≤ 1 := (div_le_one hP).mpr hMP
  have hKK : K ≤ b.K := by dsimp only [K]; exact_mod_cast min_le_left b.K b.g
  have h₁ : 4*(M : ℝ)^2*D ≤ 8*E*B*(M : ℝ)^2/K := by
    calc
      _ = (8*E*B*(M : ℝ)^2/K)*((M : ℝ)/P) := by dsimp only [D]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hclip
  have h₂ : B*(M : ℝ)/P*(32*(M : ℝ)^2/b.K) ≤ 32*B*(M : ℝ)^2/K := by
    calc
      _ = ((M : ℝ)/P)*(32*B*(M : ℝ)^2/b.K) := by ring
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) hclip).trans
        (div_le_div_of_nonneg_left (by positivity) hK hKK)
  have h₃ : (B*(M : ℝ)/P)*C*(M : ℝ)^2/K ≤ C*B*(M : ℝ)^2/K := by
    calc
      _ = ((M : ℝ)/P)*(C*B*(M : ℝ)^2/K) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hclip
  calc
    _ = 4*(M : ℝ)^2*D+2*(M : ℝ)*U+(B*(M : ℝ)/P)*(32*(M : ℝ)^2/b.K)+
        (B*(M : ℝ)/P)*C*(M : ℝ)^2/K+(4*B*M/P)*mergerGain f := by ring
    _ ≤ 8*E*B*(M : ℝ)^2/K+2*(M : ℝ)*U+32*B*(M : ℝ)^2/K+
        C*B*(M : ℝ)^2/K+(4*B*M/P)*mergerGain f :=
      add_le_add_left (add_le_add (add_le_add (add_le_add_left h₁ _) h₂) h₃) _
    _ = _ := by dsimp only [U]; ring

end WindowTree
