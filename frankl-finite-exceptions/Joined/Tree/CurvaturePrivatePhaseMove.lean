module

public import Joined.Tree.CurvatureChainPhase
public import Joined.Tree.CurvaturePartnerPhaseLaw

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Move a smooth bounded real phase along the actual private resize
while the independent partner retains its central score. The bound
uses the sum of the score and partner drift scales. -/
theorem curvature_private_phase_move {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
    (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P)
    (p p' q : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ x, |p x| ≤ 1) (hq : ∀ x, |q x| ≤ 1) (h'p : ∀ x, |p' x| ≤ B)
    (hpt : ∀ x d, |p (x+d)-p x-p' x*d| ≤ B*d^2)
    (hpl : ∀ x d, |p (x+d)-p x| ≤ B*|d|)
    (F : Row a.n → ℝ) (hF : ∀ X, |F X| ≤ 1)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) :
    let K := ((min b.K b.g : ℕ) : ℝ)
    let H := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
    let v (o : ChainOrders b) (j : ℤ) := score c ((chainOfOrders o).row j)/P
    |𝔼 o ∈ centralDisjointOrders b,
      F ((chainOfOrders o.1).row i)*(p (v o.1 i)-p (v o.1 0))*q (v o.2 0)| ≤
        i.natAbs*(16*B+2*H)/K := by
  intro K H v
  let q₀ (X : Row a.n) := q (score c X/P)
  let p₀ (X : Row a.n) := p (score c X/P)
  let w (X : Row a.n) := (HiddenField.mk .avoids b.K b.g q₀ 0).value b X
  let r (o : ChainOrders b) (i : ℤ) := (chainOfOrders o).row i
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  have hW (X : Row a.n) : |w X| ≤ 1 := by
    unfold w HiddenField.value Window.expectation
    rw [← expect_eq_sum_div_card]
    refine (abs_expect_le ..).trans ?_
    by_cases h : ((HiddenField.mk .avoids b.K b.g q₀ 0).conditionalRows b X).Nonempty
    · rw [← expect_const h (1 : ℝ)]
      exact expect_le_expect fun _ _ => hq _
    · simp [not_nonempty_iff_eq_empty.mp h]
  change |𝔼 o ∈ centralDisjointOrders b,
    (F (r o.1 i)*(p₀ (r o.1 i)-p₀ (r o.1 0)))*q₀ (r o.2 0)| ≤ _
  rw [curvature_central_partner_phase_law hm (by omega) (by omega)
    (fun o => F (r o i)*(p₀ (r o i)-p₀ (r o 0))) q₀]
  let E := 8*B/K
  let D := H/(K/2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hs := curvature_projected_score_steps f hf hm hKM hgM (by omega) (by omega) m c hc P hP
  have hPstep (i j : ℤ) (hi : |i| ≤ (M : ℤ))
      (hist : ChainOrders b → (Fin b.m → Option (Fin b.m)) × (Fin b.N → Option (Fin b.N)))
      (hDir : (j = i-1 ∧ hist = backwardChainHistory i) ∨ (j = i+1 ∧ hist = forwardChainHistory i)) :
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun t => p₀ (r t j)-p₀ (r t i)) hist o|) ≤ E := by
    have hi' := abs_le.mp hi
    have he : ∀ x y, hist x = hist y → v x i = v y i := by
      intro x y hh
      rcases hDir with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact congrArg (fun X => score c X/P) (backward_chain_history_row hm i (by omega) hh)
      · exact congrArg (fun X => score c X/P) (forward_chain_history_row hm i (by omega) hh)
    have hscore :
        (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
          (fun t => v t j-v t i) hist o|) ≤ 4*M/(K*P) ∧
        (𝔼 o : ChainOrders b, (v o j-v o i)^2) ≤ 4*M^2/(K*P^2) := by
      rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hs i hi).1
      · exact (hs i hi).2
    simpa only [v,r,p₀,add_sub_cancel] using curvature_chain_phase_step hist (fun o => v o i)
      (fun o => v o j-v o i) p p' M P K B (Nat.cast_nonneg _) hP hK hMP hB
      hp h'p hpt hpl he hscore.1 hscore.2
  have H' (i : ℤ) (hi : |i| ≤ (M : ℤ)) :=
    curvature_central_partner_phase_drift hm hKM hgM hKi hgi i hi q₀ (fun _ => hq _)
  have hh := curvature_single_phase_move hm (by omega) (by omega) F p₀ w E D hE hD hF
    (fun _ => hp _) hW (fun j hj => by
      have hJ := abs_le.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩
      exact ⟨hPstep j (j+1) hJ (forwardChainHistory j) (Or.inr ⟨rfl,rfl⟩),(H' j hJ).2⟩)
    (fun j hj => by
      have hJ := abs_le.mpr ⟨(mem_Ioc.mp hj).1.le,(mem_Ioc.mp hj).2⟩
      exact ⟨hPstep j (j-1) hJ (backwardChainHistory j) (Or.inl ⟨rfl,rfl⟩),(H' j hJ).1⟩) i hi
  refine hh.trans ?_
  let t := (i.natAbs : ℝ)
  have h₁ : Real.sqrt (2*(t*D))*Real.sqrt (2*(t*E)) ≤ t*D+t*E := by
    have hn₁ := Real.sq_sqrt (show 0 ≤ 2*(t*D) by positivity)
    have hn₂ := Real.sq_sqrt (show 0 ≤ 2*(t*E) by positivity)
    nlinarith only [sq_nonneg (Real.sqrt (2*(t*D))-Real.sqrt (2*(t*E))),hn₁,hn₂]
  calc
    _ ≤ t*E+(t*D+t*E) := add_le_add (le_refl (t*E)) h₁
    _ = _ := by dsimp only [t,E,D]; ring

end WindowTree
