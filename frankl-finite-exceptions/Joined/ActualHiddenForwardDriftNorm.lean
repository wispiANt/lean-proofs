module

public import Joined.ActualHiddenForwardHistoryDrift
public import Joined.HiddenProductAbsoluteDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The actual conditional forward drift has the outside-part
deletion bound in mean absolute norm. -/
theorem chain_hidden_forward_history_mean_abs {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (hd : F.insideSize ≤ b.m) (he : F.outsideSize ≤ b.N)
    (hl : ((b.g : ℤ)-i).toNat+((b.g : ℤ)-i).toNat ≤ b.N)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat ≤ F.outsideSize ∧
        (((b.g : ℤ)-i).toNat : ℝ)/F.outsideSize ≤ ρ)
      (((b.g : ℤ)-i).toNat+F.outsideSize ≤ b.N ∧
        ((((b.g : ℤ)-i).toNat : ℝ)/(b.N-F.outsideSize : ℕ))*
          ((F.outsideSize : ℝ)/(b.N-((b.g : ℤ)-i).toNat : ℕ)) ≤ ρ) F.mode)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat+1 ≤ F.insideSize)
      (((b.K : ℤ)+i).toNat+1+F.insideSize ≤ b.m) F.mode) :
    let C := (∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/((b.g : ℤ)-i).toNat
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun o : ChainOrders b => F.value b ((chainOfOrders o).row (i+1))-F.value b ((chainOfOrders o).row i))
      (forwardChainHistory i) e|) ≤
      C*Real.sqrt (𝔼 A ∈ slice b.m F.insideSize, 𝔼 B ∈ slice b.N F.outsideSize,
        (F.test (rankPairRow b hm (A,B)))^2) := by
  intro C
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let d := F.insideSize
  let e := F.outsideSize
  let mode := F.mode
  let g (B : Row b.N) (A : Row b.m) := F.test (rankPairRow b hm (A,B))
  let G (U : Row b.m) (B : Row b.N) := 𝔼 A ∈ hiddenPartRows mode d U, g B A
  let Δ (U : Row b.m) (V : Row b.N) := hiddenPartDeletionDrift mode e (G U) V
  have hFitO' : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ e) (l+e ≤ b.N) mode := by
    cases F <;> rename_i mode' _ _ _ _
    cases mode' <;> exact hFitO.1
  have hFitI' : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ d) (k+d ≤ b.m) mode := by
    cases F <;> rename_i mode' _ _ _ _
    cases mode' <;> omega
  have hAt (o : ChainOrders b) :
      finiteHistoryAverage (fun _ => 1)
        (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders p).row i))
        (forwardChainHistory i) o = Δ (orderedPrefix o.1 k) (orderedPrefix o.2 l) := by
    rw [finite_history_unweighted_expect]
    have H := chain_hidden_field_forward_history_drift hm F i hI₀ hI hO₀ hO hd hFitI hFitO' o
    dsimp only at H
    let S := univ.filter (fun p : ChainOrders b => forwardChainHistory i p = forwardChainHistory i o)
    have hSame (p : ChainOrders b) (hp : p ∈ S) :
        F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders p).row i) =
          F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders o).row i) := by
      rw [forward_chain_history_row hm i (by omega) (mem_filter.mp hp).2]
    convert (expect_congr rfl hSame).trans H using 1
    apply expect_congr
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
  rw [expect_comm (slice b.m k),expect_comm (slice b.m F.insideSize)]
  exact hidden_product_absolute_deletion_drift mode (show 0 < l by omega) hl he ρ hρ hFitO hFitI' g

end WindowRanks
