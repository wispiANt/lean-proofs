module

public import Joined.ForwardChainHistory
public import Joined.PairFieldHistoryDrift
public import Joined.Tree.CurvatureHistoryEnergy

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The actual projection's conditional drift in either direction.
This is the rank drift used for the stopped-field correlation,
before it is paired with a stopping indicator. -/
theorem curvature_projection_history_drift {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (i j : ℤ) (hi : |i| ≤ (M : ℤ))
    (h : ChainOrders b → (Fin b.m → Option (Fin b.m)) × (Fin b.N → Option (Fin b.N)))
    (hDir : (j = i-1 ∧ h = backwardChainHistory i) ∨ (j = i+1 ∧ h = forwardChainHistory i)) :
    let C := (∑' u : ℕ, (2*(u : ℝ))*(Real.sqrt (3/4))^u) / (((min b.K b.g : ℕ) : ℝ)/2)
    (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => pairProjectionFieldValue f ((chainOfOrders p).row j)-
        pairProjectionFieldValue f ((chainOfOrders p).row i)) h o|) ≤ 6*(M : ℝ)*C := by
  intro C
  let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let L' := Ioc (-(M : ℤ)) (M : ℤ)
  let c (z : ℤ) (o : ChainOrders b) :=
    (pairContainingField f z).value b ((chainOfOrders o).row j)-
      (pairContainingField f z).value b ((chainOfOrders o).row i)
  let v (l : ℤ) (o : ChainOrders b) :=
    (pairAvoidingField f l).value b ((chainOfOrders o).row j)-
      (pairAvoidingField f l).value b ((chainOfOrders o).row i)
  have hStep (mode : HiddenFieldMode) (t : ℤ)
      (ht : |t| ≤ HiddenFieldMode.rec (motive := fun _ => ℤ) (2*(M : ℤ)) (M : ℤ) mode) :
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p : ChainOrders b => (pairRankField f mode t).value b ((chainOfOrders p).row j)-
          (pairRankField f mode t).value b ((chainOfOrders p).row i)) h o|) ≤ C := by
    have H := pair_rank_field_history_drift f hf hm hKM hgM hKi hgi mode i t hi ht
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact H.1
    · exact H.2
  have hC (z : ℤ) (hz : z ∈ Z) : (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (c z) h o|) ≤ C :=
    hStep .contains z (abs_le.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)
  have hV (l : ℤ) (hl : l ∈ L') : (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (v l) h o|) ≤ C :=
    hStep .avoids l (abs_le.mpr ⟨(mem_Ioc.mp hl).1.le,(mem_Ioc.mp hl).2⟩)
  have hΔ (o : ChainOrders b) :
      pairProjectionFieldValue f ((chainOfOrders o).row j)-
        pairProjectionFieldValue f ((chainOfOrders o).row i) =
      (∑ z ∈ Z, c z o)-(∑ l ∈ L', v l o) := by
    simp only [pairProjectionFieldValue,Z,L',c,v,sum_sub_distrib]
    ring
  simp only [hΔ,finite_history_average_sub]
  have hTriangle (o : ChainOrders b) :
      |finiteHistoryAverage (fun _ => 1) (fun x => ∑ z ∈ Z, c z x) h o-
        finiteHistoryAverage (fun _ => 1) (fun x => ∑ l ∈ L', v l x) h o| ≤
      |finiteHistoryAverage (fun _ => 1) (fun x => ∑ z ∈ Z, c z x) h o|+
        |finiteHistoryAverage (fun _ => 1) (fun x => ∑ l ∈ L', v l x) h o| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le
      (finiteHistoryAverage (fun _ => 1) (fun x => ∑ z ∈ Z, c z x) h o) 0
      (finiteHistoryAverage (fun _ => 1) (fun x => ∑ l ∈ L', v l x) h o)
  refine (expect_le_expect (fun o _ => hTriangle o)).trans ?_
  rw [expect_add_distrib]
  refine (add_le_add (finite_history_average_sum_abs _ h Z c (fun _ => C) hC)
    (finite_history_average_sum_abs _ h L' v (fun _ => C) hV)).trans_eq ?_
  have hZ : Z.card = 4*M := by
    rw [Int.card_Ioc]
    omega
  have hL : L'.card = 2*M := by
    rw [Int.card_Ioc]
    omega
  rw [sum_const,sum_const,hZ,hL,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

private theorem bounded_hidden_field {a : Parameters} (b : Split a) (F : HiddenField a)
    (hTest : ∀ X, F.test X ∈ Set.Icc 0 1) (X : Row a.n) :
    F.value b X ∈ Set.Icc 0 1 := by
  rw [HiddenField.value,Window.expectation,← expect_eq_sum_div_card]
  refine ⟨expect_nonneg (fun Y _ => (hTest Y).1),?_⟩
  by_cases h : (F.conditionalRows b X).Nonempty
  · rw [← expect_const h (1 : ℝ)]
    exact expect_le_expect (fun Y _ => (hTest Y).2)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- The centered cutoff projection is bounded by the number of ranks
in its two sums. -/
theorem curvature_projection_amplitude {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (X : Row a.n) :
    |pairProjectionFieldValue f X| ≤ 6*(M : ℝ) := by
  let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  let G (z : ℤ) := (pairContainingField f z).value b X-(pairContainingField f z).center
  let H (j : ℤ) := (pairAvoidingField f j).value b X-(pairAvoidingField f j).center
  change |(∑ z ∈ Z,G z)-(∑ j ∈ J,H j)| ≤ _
  have hg (z : ℤ) : |G z| ≤ 1 := by
    have hv := bounded_hidden_field b (pairContainingField f z) (frozen_aggregate_trial_probability f hf z) X
    apply abs_le.mpr
    change -1 ≤ (pairContainingField f z).value b X - (if z ≤ 0 then 1 else 0) ∧
      (pairContainingField f z).value b X - (if z ≤ 0 then 1 else 0) ≤ 1
    split_ifs <;> exact ⟨by linarith [hv.1,hv.2],by linarith [hv.1,hv.2]⟩
  have hh (j : ℤ) : |H j| ≤ 1 := by
    have hv := bounded_hidden_field b (pairAvoidingField f j) (private_rank_mean_mem_unit f hf j) X
    apply abs_le.mpr
    change -1 ≤ (pairAvoidingField f j).value b X - (if j ≤ 0 then 1 else 0) ∧
      (pairAvoidingField f j).value b X - (if j ≤ 0 then 1 else 0) ≤ 1
    split_ifs <;> exact ⟨by linarith [hv.1,hv.2],by linarith [hv.1,hv.2]⟩
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => hg z))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hh j))).trans_eq ?_)
  have hZ : Z.card = 4*M := by rw [Int.card_Ioc]; omega
  have hJ : J.card = 2*M := by rw [Int.card_Ioc]; omega
  rw [sum_const,sum_const,hZ,hJ,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

/-- Squared increments of the full actual projection, using both
conditional directions of the adjacent-row chain. -/
theorem curvature_projection_actual_step_square {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (i : ℤ)
    (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) :
    let C := (∑' u : ℕ, (2*(u : ℝ))*(Real.sqrt (3/4))^u) / (((min b.K b.g : ℕ) : ℝ)/2)
    (𝔼 o : ChainOrders b,
      (pairProjectionFieldValue f ((chainOfOrders o).row (i-1))-
        pairProjectionFieldValue f ((chainOfOrders o).row i))^2) ≤ 72*(M : ℝ)^2*C := by
  intro C
  have h₀ := mem_Ioc.mp hi
  have hi' : |i| ≤ (M : ℤ) := abs_le.mpr ⟨h₀.1.le,h₀.2⟩
  have hi₁ : |i-1| ≤ (M : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  have H := curvature_history_step_square
    (fun o => pairProjectionFieldValue f ((chainOfOrders o).row i))
    (fun o => pairProjectionFieldValue f ((chainOfOrders o).row (i-1)))
    (backwardChainHistory i) (forwardChainHistory (i-1))
    (6*(M : ℝ)) (6*(M : ℝ)*C) (6*(M : ℝ)*C) (by positivity)
    (fun _ => curvature_projection_amplitude f hf _)
    (fun _ => curvature_projection_amplitude f hf _)
    (fun _ _ eq => congrArg _ (backward_chain_history_row hm i (by omega) eq))
    (fun _ _ eq => congrArg _ (forward_chain_history_row hm (i-1) (by omega) eq))
    (curvature_projection_history_drift f hf hm hKM hgM hKi hgi i (i-1) hi' _ (Or.inl ⟨rfl,rfl⟩))
    (curvature_projection_history_drift f hf hm hKM hgM hKi hgi (i-1) i hi₁ _ (Or.inr ⟨by omega,rfl⟩))
  exact H.trans_eq (by ring)

end WindowTree
