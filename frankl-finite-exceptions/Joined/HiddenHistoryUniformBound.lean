module

public import Joined.BoundedFieldDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Both actual chain directions have the same uniform mean absolute
drift bound whenever both observed parts retain their spectral room. -/
theorem hidden_history_uniform_abs_bound {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (hd : F.insideSize ≤ b.m) (he : F.outsideSize ≤ b.N)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1) (hTest : ∀ X, |F.test X| ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (hSizeI : s ≤ ((b.K : ℤ)+i).toNat ∧
      ((b.K : ℤ)+i).toNat+((b.K : ℤ)+i).toNat ≤ b.m)
    (hSizeO : s ≤ ((b.g : ℤ)-i).toNat ∧
      ((b.g : ℤ)-i).toNat+((b.g : ℤ)-i).toNat ≤ b.N)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat+1 ≤ F.insideSize ∧
        (((b.K : ℤ)+i).toNat : ℝ)/F.insideSize ≤ ρ)
      (((b.K : ℤ)+i).toNat+1+F.insideSize ≤ b.m ∧
        ((((b.K : ℤ)+i).toNat : ℝ)/(b.m-F.insideSize : ℕ))*
          ((F.insideSize : ℝ)/(b.m-((b.K : ℤ)+i).toNat : ℕ)) ≤ ρ) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+1 ≤ F.outsideSize ∧
        (((b.g : ℤ)-i).toNat : ℝ)/F.outsideSize ≤ ρ)
      (((b.g : ℤ)-i).toNat+1+F.outsideSize ≤ b.N ∧
        ((((b.g : ℤ)-i).toNat : ℝ)/(b.N-F.outsideSize : ℕ))*
          ((F.outsideSize : ℝ)/(b.N-((b.g : ℤ)-i).toNat : ℕ)) ≤ ρ) F.mode) :
    let C := (∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/s
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i-1))-F.value b ((chainOfOrders p).row i))
      (backwardChainHistory i) e|) ≤ C ∧
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders p).row i))
      (forwardChainHistory i) e|) ≤ C := by
  intro C
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let d := F.insideSize
  let e := F.outsideSize
  let T := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
  let N := Real.sqrt (𝔼 A ∈ slice b.m d, 𝔼 B ∈ slice b.N e,
    (F.test (rankPairRow b hm (A,B)))^2)
  have hB := product_bounded_field_square_root hm F hTest hd he
  have hT : 0 ≤ T := tsum_nonneg (fun _ => by positivity)
  have hK : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ b.m ∧ (((k : ℝ)/(b.m-d : ℕ))*((d : ℝ)/(b.m-k : ℕ)) ≤ ρ)) F.mode := by
    cases F <;> rename_i fmode _ _ _ _
    cases fmode <;> exact ⟨by have := hFitI.1; omega,hFitI.2⟩
  have hL : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ e ∧ (l : ℝ)/e ≤ ρ)
      (l+e ≤ b.N ∧ (((l : ℝ)/(b.N-e : ℕ))*((e : ℝ)/(b.N-l : ℕ)) ≤ ρ)) F.mode := by
    cases F <;> rename_i fmode _ _ _ _
    cases fmode <;> exact ⟨by have := hFitO.1; omega,hFitO.2⟩
  have hK' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+1 ≤ d) (k+1+d ≤ b.m) F.mode := by
    cases F <;> rename_i fmode _ _ _ _
    cases fmode <;> exact hFitI.1
  have hL' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+1 ≤ e) (l+1+e ≤ b.N) F.mode := by
    cases F <;> rename_i fmode _ _ _ _
    cases fmode <;> exact hFitO.1
  have hNorm (p : ℕ) (hp : s ≤ p) : (T/(p : ℝ))*N ≤ C := by
    exact (mul_le_of_le_one_right (div_nonneg hT (Nat.cast_nonneg _)) hB).trans
      (div_le_div_of_nonneg_left hT hs hp)
  refine ⟨?_,?_⟩
  · exact (chain_hidden_backward_history_mean_abs hm F i hI₀ hI.le hO₀.le hO hd he
      hSizeI.2 ρ hρ hK hL').trans (hNorm k hSizeI.1)
  · exact (chain_hidden_forward_history_mean_abs hm F i hI₀.le hI hO₀ hO.le hd he
      hSizeO.2 ρ hρ hL hK').trans (hNorm l hSizeO.1)

end WindowRanks
