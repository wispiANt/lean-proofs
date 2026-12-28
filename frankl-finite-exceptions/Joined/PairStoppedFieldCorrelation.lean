module

public import Joined.FiniteHistoryLinearity
public import Joined.PairFieldHistoryDrift
public import Joined.PrivateStoppedFieldDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem pair_projection_history_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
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

/-- The stopped-to-central correlation of §24.3(2), on the actual
private chain and with the numerical short-window margins. -/
theorem pair_stopped_to_central_correlation {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) :
    let C := (∑' u : ℕ, (2*(u : ℝ))*(Real.sqrt (3/4))^u) / (((min b.K b.g : ℕ) : ℝ)/2)
    |f.average (fun o u => (f.cutoff o u : ℝ)*
      (pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u)) -
        pairProjectionFieldValue f ((chainOfOrders o).row 0)))| ≤
      24*(M : ℝ)^3*C := by
  intro C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have H := private_cutoff_stopped_field_drift f hf hm (by exact ⟨by omega,by omega⟩)
    (pairProjectionFieldValue f) (6*(M : ℝ)*C) (by positivity)
    (fun i hi => pair_projection_history_bound f hf hm hKM hgM hKi hgi i (i-1)
      (abs_le.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩) _ (Or.inl ⟨rfl,rfl⟩))
    (fun i hi => pair_projection_history_bound f hf hm hKM hgM hKi hgi i (i+1)
      (abs_le.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩) _ (Or.inr ⟨rfl,rfl⟩))
  exact H.trans_eq (by ring)

end WindowRanks
