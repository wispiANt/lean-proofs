module

public import Joined.FirstStopSampleMoment
public import Joined.HiddenFieldOutsideExchangeEnergy
public import Joined.HiddenFieldVariationEnvelope
public import Joined.LinearExchangeEnergy
public import Joined.RoundingFieldBoxGeometry
public import Joined.RoundingPartGeometry

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The exchange sum commutes with summing fields and subtracting
a normalized linear score and an arbitrary fixed function of the
other coordinate. -/
theorem rounding_residual_exchange_sum {n : ℕ} {J : Type*} [Fintype J]
    (F : J → Row n → ℝ) (s B : ℝ) (c : Fin n → ℝ) (hc : ∑ x, c x = 0) (U : Row n) :
    hiddenExchangeSum (fun X => (∑ j, F j X)-B-s*score c X) U =
      (∑ j, hiddenExchangeSum (F j) U)+2*(n : ℝ)*(s*score c U) := by
  classical
  let L := hiddenExchangeSum (score c) U
  have hL := centered_linear_exchange_sum c hc U
  have H : hiddenExchangeSum (fun X => (∑ j, F j X)-B-s*score c X) U =
      (∑ j, hiddenExchangeSum (F j) U)-s*L := by
    unfold hiddenExchangeSum L
    have h (p : DistinctLabelPair n) :
        ((∑ j, F j (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding))-B-
          s*score c (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding))-
        ((∑ j, F j U)-B-s*score c U) =
          (∑ j, (F j (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-F j U))-
          s*(score c (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-score c U) := by
      rw [sum_sub_distrib]
      ring
    dsimp only
    rw [sum_congr rfl (fun p _ => h p),sum_sub_distrib,← mul_sum,
      sum_comm (s := (univ : Finset (DistinctLabelPair n)))]
    rfl
  rw [H]
  change _ - s*hiddenExchangeSum (score c) U = _
  rw [hL]
  ring

/-- Each field's terminal exchange norm is at most the
population size times a constant depending on the hidden margin. -/
theorem rounding_hidden_terminal_exchange {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (W : ℕ) (R c : ℝ) (hc : 0 < c) (hR : (W : ℝ) ≤ R)
    (hK : 0 < b.K) (hg : 0 < b.g) (hW : W ≤ b.K ∧ W ≤ b.g)
    (hI : 2*(b.K+W) ≤ b.m) (hO : 2*(b.g+W) ≤ b.N)
    (hMargin : 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ))
    (hF : ∀ X, |F.test X| ≤ 1)
    (hField : ∀ X : Row a.n,
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      (F.conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-F.insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-F.outsideSize) F.mode) :
    let k := b.K+W
    let l := b.g+W
    let C := 4*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+c/2)))^j)
    let φ (U : Row b.m) (V : Row b.N) := F.value b (rankPairRow b hm (U,V))
    Real.sqrt (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (hiddenExchangeSum (fun X => φ X V) U)^2)
      ≤ C*(b.m : ℝ)*F.deviation b ∧
    Real.sqrt (𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, (hiddenExchangeSum (φ U) V)^2)
      ≤ C*(b.N : ℝ)*F.deviation b := by
  classical
  intro k l C φ
  have hk : 0 < k := by dsimp [k]; omega
  have hl : 0 < l := by dsimp [l]; omega
  have hI' : k+k ≤ b.m := by dsimp [k]; omega
  have hO' : l+l ≤ b.N := by dsimp [l]; omega
  let ρ := 1/(1+c/2)
  let z := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
  have hz : 0 ≤ z := tsum_nonneg fun _ => by positivity
  have hρ : ρ ∈ Set.Ico 0 1 :=
    ⟨by positivity,(div_lt_one (by positivity : 0 < 1+c/2)).mpr (by linarith)⟩
  have hBox := rounding_field_box_geometry b hm F W R c hR hW
    (by dsimp [k] at hI'; omega) (by dsimp [l] at hO'; omega) hField
  have hT := hBox.2 k l (by dsimp [k]; omega) (le_refl _) (by dsimp [l]; omega) (le_refl _)
  have hkFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-k)
      (c*(b.K : ℝ) ≤ (b.m : ℝ)-k-F.insideSize) F.mode := by
    have H := hT.2
    generalize F.mode = mode at H ⊢
    cases mode <;> exact H.1
  have hlFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-l)
      (c*(b.g : ℝ) ≤ (b.N : ℝ)-l-F.outsideSize) F.mode := by
    have H := hT.2
    generalize F.mode = mode at H ⊢
    cases mode <;> exact H.2
  have hGeomI := rounding_part_terminal_geometry b.m b.K W F.insideSize c hc hK hW.1 hI
    hBox.1.1 hMargin.1 F.mode hkFit
  have hGeomO := rounding_part_terminal_geometry b.N b.g W F.outsideSize c hc hg hW.2 hO
    hBox.1.2 hMargin.2 F.mode hlFit
  have hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ F.insideSize) (k+F.insideSize ≤ b.m) F.mode := by
    have H := hGeomI.2.1
    generalize F.mode = mode at H ⊢
    cases mode <;> exact H.1
  have hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.outsideSize) (l+F.outsideSize ≤ b.N) F.mode := by
    have H := hGeomO.2.1
    generalize F.mode = mode at H ⊢
    cases mode <;> exact H.1
  have hEI := (hidden_field_terminal_exchange_energy b hm F k l hk hI' hBox.1.1 ρ hρ
    hGeomI.2.1 hFitO hF hT.1).1
  have hEO := hidden_field_outside_exchange_energy b hm F k l hl hO' hBox.1.2 ρ hρ
    hGeomO.2.1 hFitI hF hT.1
  have hCalc (n t : ℕ) (ht : 0 < t) (hnt : t ≤ n) :
      Real.sqrt (((2*(t : ℝ)*(((n-t : ℕ) : ℝ)+1))*(z/t))^2*(F.deviation b)^2)
        ≤ C*(n : ℝ)*F.deviation b := by
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    have hEq : (2*(t : ℝ)*(((n-t : ℕ) : ℝ)+1))*(z/t) = (2*((n-t : ℕ) : ℝ)+2)*z := by
      field_simp
      <;> ring
    have hD : 0 ≤ F.deviation b := Real.sqrt_nonneg _
    rw [hEq,← mul_pow,Real.sqrt_sq (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    change (2*((n-t : ℕ) : ℝ)+2)*z ≤ (4*z)*(n : ℝ)
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hz
    have H : ((n-t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
    have H' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  exact ⟨(Real.sqrt_le_sqrt hEI).trans (hCalc b.m k hk (by omega)),
    (Real.sqrt_le_sqrt hEO).trans (hCalc b.N l hl (by omega))⟩

end WindowRanks
