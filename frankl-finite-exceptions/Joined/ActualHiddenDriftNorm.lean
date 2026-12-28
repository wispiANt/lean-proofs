module

public import Joined.ActualHiddenHistoryDrift
public import Joined.ForwardChainHistory

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem expect_abs_le_sqrt_square {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    (𝔼 x ∈ S, |f x|) ≤ Real.sqrt (𝔼 x ∈ S, (f x)^2) := by
  by_cases h : S.Nonempty
  · have H := expect_mul_sq_le_sq_mul_sq S (fun x => |f x|) (fun _ => 1)
    simp only [mul_one,one_pow,expect_const h,sq_abs] at H
    apply (sq_le_sq₀ (expect_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact H
  · simp [not_nonempty_iff_eq_empty.mp h]

open Classical in
/-- The actual conditional backward drift has a uniform mean absolute
bound from the two-part deletion spectrum. -/
theorem chain_hidden_backward_history_mean_abs {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (hd : F.insideSize ≤ b.m) (he : F.outsideSize ≤ b.N)
    (hk : ((b.K : ℤ)+i).toNat+((b.K : ℤ)+i).toNat ≤ b.m)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat ≤ F.insideSize ∧
        (((b.K : ℤ)+i).toNat : ℝ)/F.insideSize ≤ ρ)
      (((b.K : ℤ)+i).toNat+F.insideSize ≤ b.m ∧
        ((((b.K : ℤ)+i).toNat : ℝ)/(b.m-F.insideSize : ℕ))*
          ((F.insideSize : ℝ)/(b.m-((b.K : ℤ)+i).toNat : ℕ)) ≤ ρ) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+1 ≤ F.outsideSize)
      (((b.g : ℤ)-i).toNat+1+F.outsideSize ≤ b.N) F.mode) :
    let C := (∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/((b.K : ℤ)+i).toNat
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun o : ChainOrders b => F.value b ((chainOfOrders o).row (i-1))-F.value b ((chainOfOrders o).row i))
      (backwardChainHistory i) e|) ≤
      C*Real.sqrt (𝔼 A ∈ slice b.m F.insideSize, 𝔼 B ∈ slice b.N F.outsideSize,
        (F.test (rankPairRow b hm (A,B)))^2) := by
  intro C
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let d := F.insideSize
  let e := F.outsideSize
  let mode := F.mode
  let g (A : Row b.m) (B : Row b.N) := F.test (rankPairRow b hm (A,B))
  let G (V : Row b.N) (A : Row b.m) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
  let Δ (U : Row b.m) (V : Row b.N) := hiddenPartDeletionDrift mode d (G V) U
  have hFitI' : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ d) (k+d ≤ b.m) mode := by
    cases F <;> rename_i mode' _ _ _ _
    cases mode' <;> exact hFitI.1
  have hFitO' : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ e) (l+e ≤ b.N) mode := by
    cases F <;> rename_i mode' _ _ _ _
    cases mode' <;> omega
  have hAt (o : ChainOrders b) :
      finiteHistoryAverage (fun _ => 1)
        (fun o : ChainOrders b => F.value b ((chainOfOrders o).row (i-1))-F.value b ((chainOfOrders o).row i))
        (backwardChainHistory i) o = Δ (orderedPrefix o.1 k) (orderedPrefix o.2 l) := by
    rw [finite_history_unweighted_expect]
    have H := chain_hidden_field_backward_history_drift hm F i hI₀ hI hO₀ hO he hFitI' hFitO o
    dsimp only at H
    let S := univ.filter (fun p : ChainOrders b => backwardChainHistory i p = backwardChainHistory i o)
    have hSame (p : ChainOrders b) (hp : p ∈ S) :
        F.value b ((chainOfOrders p).row (i-1))-F.value b ((chainOfOrders p).row i) =
          F.value b ((chainOfOrders p).row (i-1))-F.value b ((chainOfOrders o).row i) := by
      rw [backward_chain_history_row hm i (by omega) (mem_filter.mp hp).2]
    convert (expect_congr rfl hSame).trans H using 1
    · apply expect_congr
      · ext p
        simp [S]
      · intro p _
        rfl
  have hMarg (A : Row b.m → Row b.N → ℝ) :
      (𝔼 o : ChainOrders b, A (orderedPrefix o.1 k) (orderedPrefix o.2 l)) =
      𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, A U V := by
    rw [← univ_product_univ,expect_product]
    simp_rw [uniform_order_prefix (show l ≤ b.N by omega)]
    exact uniform_order_prefix (k := k) (show k ≤ b.m by omega) (fun x => 𝔼 V ∈ slice b.N l, A x V)
  simp only [hAt]
  refine le_trans (le_of_eq (hMarg (fun U V => |Δ U V|))) ?_
  rw [← expect_product _ _ (fun p => |Δ p.1 p.2|)]
  refine (expect_abs_le_sqrt_square _ (fun p : Row b.m × Row b.N => Δ p.1 p.2)).trans ?_
  rw [expect_product,expect_comm]
  have h := hidden_product_deletion_drift_bound mode (show 0 < k by omega) hk hd ρ hρ hFitI hFitO' g
  change (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (Δ U V)^2) ≤
    C^2*(𝔼 A ∈ slice b.m d, 𝔼 B ∈ slice b.N e, (g A B)^2) at h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC])

end WindowRanks
