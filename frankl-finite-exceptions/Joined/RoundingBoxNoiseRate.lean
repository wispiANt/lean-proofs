module

public import Joined.RoundingResidualExchangeBound
public import Joined.RoundingStoppedNoiseExperiment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 1400000 in
/-- In one finite box the squared noise error is bounded by the
normalized terminal residual norm and the two width fractions. -/
theorem rounding_box_noise_rate {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a) (W : ℕ) (R c S : ℝ)
    (hc : 0 < c) (hS : 1 ≤ S) (hR : (W : ℝ) ≤ R)
    (hW : 2 ≤ b.K-W ∧ 2 ≤ b.g-W) (hK : 2*(b.K+W) ≤ b.m) (hG : 2*(b.g+W) ≤ b.N)
    (hMargin : 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ))
    (hF : ∀ j X, |(F j).test X| ≤ 1)
    (hField : ∀ j (X : Row a.n),
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      ((F j).conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-(F j).insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-(F j).outsideSize) (F j).mode)
    (hCut : ∀ o u, |f.cutoff o u| ≤ (W : ℤ))
    (β : ℝ) (v : Fin a.n → ℝ) (hv : CenteredOnParts b v)
    (C : ℝ) (hC : 0 ≤ C) (hDev : (∑ j, (F j).deviation b) ≤ C*S)
    (hCoef : (∑ x, (v x)^2) ≤ C*(a.r : ℝ)*S^2)
    (hRateI : (a.r : ℝ)*((b.K : ℝ)/b.m) ≤ 2)
    (hRateO : (a.r : ℝ)*((b.g : ℝ)/b.N) ≤ 2) :
    let k := b.K+W
    let l := b.g+W
    let p := 1/(((4 : ℕ) : ℝ)*S^2)
    let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
    let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
    let r := roundingTerminalResidual b hm F W β d₁ d₂
    let A := Real.sqrt (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (r U V)^2)
    let Z (o : ChainOrders b) := score v ((chainOfOrders o).row 0)
    let Φ (X : Row a.n) := ∑ j, (F j).value b X
    let E (o σ : ChainOrders b) (u : Fin f.count) :=
      let o' := pairRoundingRelabel o σ
      let s := max (f.cutoff o u) (f.cutoff o' u)
      Φ ((chainOfOrders o').row s)-Φ ((chainOfOrders o).row s)-(Z o'-Z o)
    let H := 4*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+c/2)))^j)
    let Q := H*C+4*Real.sqrt (4*C)
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      (E x.1 x.2.2.1 x.2.2.2)^2) ≤
      96*Q*(A/S)+3072*C*((W : ℝ)/b.K+(W : ℝ)/b.g) := by
  classical
  intro k l p d₁ d₂ r A Z Φ E H Q
  have hp : p ∈ Set.Icc 0 1 := by
    have hS' : 1 ≤ S^2 := by nlinarith only [hS,sq_nonneg (S-1)]
    unfold p
    exact ⟨by positivity,(div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hk : k ≤ b.m := by dsimp [k]; omega
  have hl : l ≤ b.N := by dsimp [l]; omega
  have hK₀ : 2 ≤ b.K := (hW.1.trans (Nat.sub_le ..))
  have hG₀ : 2 ≤ b.g := (hW.2.trans (Nat.sub_le ..))
  have hK₁ : (0 : ℝ) < b.K := by exact_mod_cast (show 0 < b.K by omega)
  have hG₁ : (0 : ℝ) < b.g := by exact_mod_cast (show 0 < b.g by omega)
  have hm₁ : (0 : ℝ) < b.m := by exact_mod_cast (show 0 < b.m by omega)
  have hn₁ : (0 : ℝ) < b.N := by exact_mod_cast (show 0 < b.N by omega)
  have hS₁ : 0 < S := zero_lt_one.trans_le hS
  have hW' : W ≤ b.K ∧ W ≤ b.g := ⟨by have := hW.1; omega,by have := hW.2; omega⟩
  have hB (j : J) := rounding_field_box_geometry b hm (F j) W R c hR hW' hk hl (hField j)
  have hT (j : J) := (hB j).2 k l (by dsimp [k]; omega) (le_refl _) (by dsimp [l]; omega) (le_refl _)
  have hFitI (j : J) : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ (F j).insideSize) (k+(F j).insideSize ≤ b.m) (F j).mode := by
    have Q := (hT j).2
    have Hc : 0 ≤ c*(b.K : ℝ) := by positivity
    generalize (F j).mode = mode at Q ⊢
    cases mode
    · exact_mod_cast (show (k : ℝ) ≤ (F j).insideSize by linarith only [Q.1,Hc])
    · exact_mod_cast (show (k : ℝ)+(F j).insideSize ≤ b.m by linarith only [Q.1,Hc])
  have hFitO (j : J) : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ (F j).outsideSize) (l+(F j).outsideSize ≤ b.N) (F j).mode := by
    have Q := (hT j).2
    have Hc : 0 ≤ c*(b.g : ℝ) := by positivity
    generalize (F j).mode = mode at Q ⊢
    cases mode
    · exact_mod_cast (show (l : ℝ) ≤ (F j).outsideSize by linarith only [Q.2,Hc])
    · exact_mod_cast (show (l : ℝ)+(F j).outsideSize ≤ b.N by linarith only [Q.2,Hc])
  have hMapI : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
    map_orderEmbOfFin_univ _ _
  have hMapO : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
    map_orderEmbOfFin_univ _ _
  have hCenI : ∑ x, d₁ x = 0 := by simpa only [← hMapI,sum_map,d₁] using hv.1
  have hCenO : ∑ x, d₂ x = 0 := by simpa only [← hMapO,sum_map,d₂] using hv.2
  have hEnI : (∑ x, (d₁ x)^2) ≤ C*(a.r : ℝ)*S^2 := by
    rw [show (∑ x, (d₁ x)^2) = ∑ x ∈ initialSegment a.n b.m, (v x)^2 by rw [← hMapI,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoef
  have hEnO : (∑ x, (d₂ x)^2) ≤ C*(a.r : ℝ)*S^2 := by
    rw [show (∑ x, (d₂ x)^2) = ∑ x ∈ (initialSegment a.n b.m)ᶜ, (v x)^2 by rw [← hMapO,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoef
  have hLin {n t w : ℕ} (hn : 2*(t+w) ≤ n) (ht : 2 ≤ t) (hw : w ≤ t)
      (d : Fin n → ℝ) (hd : ∑ x, d x = 0)
      (hE : (∑ x, (d x)^2) ≤ C*(a.r : ℝ)*S^2)
      (hRate : (a.r : ℝ)*((t : ℝ)/n) ≤ 2) :
      Real.sqrt (𝔼 U ∈ slice n (t+w), (score d U)^2) ≤ Real.sqrt (4*C)*S := by
    have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hF' : (a.r : ℝ)*(((t+w : ℕ) : ℝ)/n) ≤ 4 := by
      have hSm : ((t+w : ℕ) : ℝ) ≤ 2*(t : ℝ) := by exact_mod_cast (show t+w ≤ 2*t by omega)
      calc
        _ ≤ (a.r : ℝ)*((2*(t : ℝ))/n) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSm hN.le) (Nat.cast_nonneg _)
        _ = 2*((a.r : ℝ)*((t : ℝ)/n)) := by ring
        _ ≤ 4 := by linarith only [hRate]
    have H := rounding_centered_slice_score_energy (k := t+w) (by omega) (by omega) d hd
    refine (Real.sqrt_le_sqrt (H.trans (mul_le_mul_of_nonneg_left hE (by positivity)))).trans ?_
    rw [show (((t+w : ℕ) : ℝ)/(n : ℝ))*(C*(a.r : ℝ)*S^2) =
      ((a.r : ℝ)*(((t+w : ℕ) : ℝ)/n))*C*S^2 by ring]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF' hC) (sq_nonneg _))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4*C),Real.sqrt_sq hS₁.le]
  let a₁ := (((b.m-b.K : ℕ) : ℝ)/((b.m-k : ℕ) : ℝ))
  let a₂ := (((b.N-b.g : ℕ) : ℝ)/((b.N-l : ℕ) : ℝ))
  have hScale {n t : ℕ} (hFit : t+t ≤ n) (ht : 0 < t) (j : ℕ) :
      0 ≤ (((n-j : ℕ) : ℝ)/((n-t : ℕ) : ℝ)) ∧
      (((n-j : ℕ) : ℝ)/((n-t : ℕ) : ℝ)) ≤ 2 := by
    refine ⟨by positivity,(div_le_iff₀ (by exact_mod_cast (show 0 < n-t by omega))).mpr ?_⟩
    exact_mod_cast (show n-j ≤ 2*(n-t) by omega)
  have hS₁' : 0 ≤ a₁ ∧ a₁ ≤ 2 := hScale (by dsimp [k] at hk ⊢; omega) (by dsimp [k]; omega) b.K
  have hS₂' : 0 ≤ a₂ ∧ a₂ ≤ 2 := hScale (by dsimp [l]; omega) (by dsimp [l]; omega) b.g
  have hFieldEx (j : J) := rounding_hidden_terminal_exchange b hm (F j) W R c hc hR
    (by omega) (by omega) hW' hK hG hMargin (hF j) (hField j)
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  let I := Real.sqrt (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k,
    (hiddenExchangeSum (fun X => r X V) U)^2)
  let O := Real.sqrt (𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l,
    (hiddenExchangeSum (r U) V)^2)
  have hEI : I ≤ Q*(b.m : ℝ)*S := by
    have H' := rounding_residual_exchange_bound (k := k) (l := l)
      (fun j U V => (F j).value b (rankPairRow b hm (U,V))) a₁ hS₁'.1 d₁ hCenI
      (fun V => β+a₂*score d₂ V) (H*b.m) (fun j => (F j).deviation b) (fun j => (hFieldEx j).1)
      (powersetCard_nonempty.mpr (by simpa using hl))
    have hEq (U : Row b.m) (V : Row b.N) :
        (∑ j, (F j).value b (rankPairRow b hm (U,V)))-(β+a₂*score d₂ V)-a₁*score d₁ U = r U V := by
      unfold r roundingTerminalResidual a₁ a₂ k l
      ring
    simp only [hEq] at H'
    refine H'.trans ?_
    have hi := hLin hK hK₀ hW'.1 d₁ hCenI hEnI hRateI
    have hD := mul_le_mul_of_nonneg_left hDev (show 0 ≤ H*b.m by positivity)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hS₁'.2 (show 0 ≤ 2*(b.m : ℝ) by positivity))
      hi (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*(b.m : ℝ)*2)
    unfold Q
    nlinarith only [hD,hh]
  have hEO : O ≤ Q*(b.N : ℝ)*S := by
    have H' := rounding_residual_exchange_bound (k := l) (l := k)
      (fun j V U => (F j).value b (rankPairRow b hm (U,V))) a₂ hS₂'.1 d₂ hCenO
      (fun U => β+a₁*score d₁ U) (H*b.N) (fun j => (F j).deviation b) (fun j => (hFieldEx j).2)
      (powersetCard_nonempty.mpr (by simpa using hk))
    have hEq (U : Row b.m) (V : Row b.N) :
        (∑ j, (F j).value b (rankPairRow b hm (U,V)))-(β+a₁*score d₁ U)-a₂*score d₂ V = r U V := by
      unfold r roundingTerminalResidual a₁ a₂ k l
      ring
    simp only [hEq] at H'
    refine H'.trans ?_
    have hi := hLin hG hG₀ hW'.2 d₂ hCenO hEnO hRateO
    have hD := mul_le_mul_of_nonneg_left hDev (show 0 ≤ H*b.N by positivity)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hS₂'.2 (show 0 ≤ 2*(b.N : ℝ) by positivity))
      hi (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*(b.N : ℝ)*2)
    unfold Q
    nlinarith only [hD,hh]
  have hL {n t : ℕ} (hN : 0 < (n : ℝ)) (hT : 0 < (t : ℝ))
      (d : Fin n → ℝ) (hE : (∑ x, (d x)^2) ≤ C*(a.r : ℝ)*S^2)
      (hRate : (a.r : ℝ)*((t : ℝ)/n) ≤ 2) :
      (512*(W : ℝ)/(n : ℝ))*(4*p*(∑ x, (d x)^2)) ≤ 1024*C*((W : ℝ)/t) := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*p by positivity))
      (show 0 ≤ 512*(W : ℝ)/(n : ℝ) by positivity)
    refine h₁.trans ?_
    have hRate' := mul_le_mul_of_nonneg_left hRate (show 0 ≤ 512*C*((W : ℝ)/t) by positivity)
    convert hRate' using 1
    · unfold p
      field_simp
      <;> ring
    · ring
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hQI : 2*(2*p/(b.m : ℝ)*A*I) ≤ Q*(A/S) := by
    have H' := mul_le_mul_of_nonneg_left hEI (show 0 ≤ 2*p/(b.m : ℝ)*A by positivity)
    refine (mul_le_mul_of_nonneg_left H' (by norm_num)).trans_eq ?_
    unfold p
    field_simp
    <;> ring
  have hQO : 2*(2*p/(b.N : ℝ)*A*O) ≤ Q*(A/S) := by
    have H' := mul_le_mul_of_nonneg_left hEO (show 0 ≤ 2*p/(b.N : ℝ)*A by positivity)
    refine (mul_le_mul_of_nonneg_left H' (by norm_num)).trans_eq ?_
    unfold p
    field_simp
    <;> ring
  have H' := rounding_stopped_noise_experiment f hf hm F W hW hK hG hFitI hFitO hCut β v p hp
  refine H'.trans ?_
  change 48*(2*(2*p/(b.m : ℝ)*A*I)+2*(2*p/(b.N : ℝ)*A*O))+
    3*((512*(W : ℝ)/(b.m : ℝ))*(4*p*(∑ x, (d₁ x)^2)))+
    3*((512*(W : ℝ)/(b.N : ℝ))*(4*p*(∑ x, (d₂ x)^2))) ≤ _
  have hLI := hL hm₁ hK₁ d₁ hEnI hRateI
  have hLO := hL hn₁ hG₁ d₂ hEnO hRateO
  linarith only [hQI,hQO,hLI,hLO]

end WindowRanks
