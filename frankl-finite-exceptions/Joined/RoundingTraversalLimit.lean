module

public import Joined.PairRoundingConditioning
public import Joined.RoundingActualUniformControls
public import Joined.RoundingDyadicLimit
public import Joined.RoundingSequenceWidth
public import Joined.RoundingTraversalEnvelopes
public import Joined.RoundingWindowSmallBudgets

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

open Classical in
set_option maxHeartbeats 1000000 in
/-- The two actual stopped paths change their respective field by
a vanishing amount relative to one plus the gap between cutoffs. -/
theorem rounding_actual_traversal_limit (D : PairCutoffSequence) (c₁ : ℝ)
    (hc₁ : 0 < c₁) (hD : D.Valid c₁) (F : RoundingFieldSequence D) (S R : ℕ → ℝ)
    (hV : F.Valid S R)
    (hSR : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hSmall : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hBound : ∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i)
    (noisy : Bool) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i =>
      ∑ x : PairRoundingOutcome (Split.pure (D.s.params i) (D.K i)) (D.tests i).count,
        let o := x.1
        let o' := pairRoundingRelabel o x.2.2.1
        let v := x.2.2.2
        let t := (D.tests i).cutoff o v
        let s := (D.tests i).cutoff o' v
        let q := if noisy then o' else o
        let r := (D.tests i).cutoff q v
        if δ*(1+|((s-t : ℤ) : ℝ)|) <
          |F.value i ((chainOfOrders q).row r)-F.value i ((chainOfOrders q).row (max t s))|
        then pairRoundingOutcomeWeight (D.tests i) (1/(((4 : ℕ) : ℝ)*S i^2)) x else 0) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,hV⟩ := hV
  let b i := Split.pure (D.s.params i) (D.K i)
  let f := D.tests
  let Ω i := PairRoundingOutcome (b i) (f i).count
  let p i := 1/(((4 : ℕ) : ℝ)*S i^2)
  let w (i : ℕ) (x : Ω i) := pairRoundingOutcomeWeight (f i) (p i) x
  let O i := ChainOrders (b i)
  let scale (i : ℕ) (o σ : O i) (v : Fin (f i).count) := 1+
    |(((f i).cutoff (pairRoundingRelabel o σ) v-(f i).cutoff o v : ℤ) : ℝ)|
  let err (i : ℕ) (o σ : O i) (v : Fin (f i).count) :=
    let s := (f i).cutoff (pairRoundingRelabel o σ) v
    let t := (f i).cutoff o v
    let q := if noisy then pairRoundingRelabel o σ else o
    |F.value i ((chainOfOrders q).row ((f i).cutoff q v))-
      F.value i ((chainOfOrders q).row (max t s))|
  let P (δ : ℝ) (i : ℕ) := ∑ x : Ω i,
    if δ*scale i x.1 x.2.2.1 x.2.2.2 < err i x.1 x.2.2.1 x.2.2.2 then w i x else 0
  change ∀ δ : ℝ, 0 < δ → Tendsto (P δ) atTop (𝓝 0)
  have hp : ∀ᶠ i in atTop, p i ∈ Set.Icc 0 1 := by
    filter_upwards [hSR] with i hi
    have hS : 1 ≤ S i^2 := by nlinarith only [hi.1,sq_nonneg (S i-1)]
    unfold p
    exact ⟨by positivity,(div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hw : ∀ᶠ i in atTop, ∀ x, 0 ≤ w i x := by
    filter_upwards [hp,hD.2.2.2.2] with i hpi hfi
    exact pair_rounding_weight_nonneg (f i) hfi _ hpi
  have hWidth := rounding_sequence_width D c₁ c hc₁ hc hD R
    (hSR.mono fun _ h => zero_le_one.trans (h.1.trans h.2)) hBound
  obtain ⟨_,hs,hW⟩ := rounding_window_small_budgets D c₁ hc₁ hD S R hSR hSmall
  let A := 192*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+c/2)))^j)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  let B := 4*A*C^2+2*C^2/(c*c₁)
  have hB : 0 ≤ B := by unfold B; positivity
  let d i := (2*A*C)*(S i/(D.K i : ℝ))
  let q i := B*(R i*S i/(D.K i : ℝ)+R i^2/(D.K i : ℝ))
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_zero] using tendsto_const_nhds.mul hs
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q,mul_zero] using tendsto_const_nhds.mul hW
  let E (η : ℝ) (i : ℕ) := (d i/η)^2+(q i/η)^2
  refine rounding_dyadic_probability_limit P ?_ ?_ 4 (by norm_num) E ?_ ?_
  · intro δ hδ
    filter_upwards [hw] with i hwi
    exact sum_nonneg fun x _ => by split_ifs <;> first | exact hwi x | exact le_rfl
  · intro δ ε hδ hδε
    filter_upwards [hw] with i hwi
    unfold P
    apply sum_le_sum
    intro x _
    have H : 0 ≤ scale i x.1 x.2.2.1 x.2.2.2 := by unfold scale; positivity
    by_cases he : ε*scale i x.1 x.2.2.1 x.2.2.2 < err i x.1 x.2.2.1 x.2.2.2
    · rw [if_pos he,if_pos ((mul_le_mul_of_nonneg_right hδε H).trans_lt he)]
    · rw [if_neg he]
      split_ifs <;> first | exact hwi x | exact le_rfl
  · intro η hη
    simpa only [E,zero_div,zero_pow (show (2 : ℕ) ≠ 0 by decide),add_zero] using
      ((hd.div_const η).pow 2).add ((hq.div_const η).pow 2)
  · intro η hη
    filter_upwards [hWidth,hV,hSR,hp,hD.2.2.2.2] with i hWi hVi hSi hpi hfi
    let W := min (D.M i) ⌊R i⌋₊
    let J := Fin (F.count i)
    let Y := F.field i
    let k := (D.K i : ℝ)
    have hk : 0 < k := by
      change 0 < (D.K i : ℝ)
      exact_mod_cast (show 0 < D.K i from hWi.2.1)
    have hS₀ : 0 ≤ S i := zero_le_one.trans hSi.1
    have hR : 0 ≤ R i := zero_le_one.trans (hSi.1.trans hSi.2)
    obtain ⟨hm,hK,hG,hGap,hWR,hWK,hWG,hI,hO,hMI,hMO,hCut⟩ := hWi
    have hField (j : J) (X : Row (D.s.params i).n) (hx : |(prefixCount (b i).m X : ℝ)-(b i).K| ≤ R i)
        (hy : |((X.card-prefixCount (b i).m X : ℕ) : ℝ)-(b i).g| ≤ R i) :=
      (hVi.2.2 j).2.2.2 X hx hy
    obtain ⟨B₁,Q₁,hB₁,hQ₁,hEnv⟩ := rounding_actual_uniform_controls (b i) hm Y W (R i) c c₁ hc hc₁
      hWR hGap hK hG ⟨hWK,hWG⟩ hI hO ⟨hMI,hMO⟩ (fun j => (hVi.2.2 j).1)
      (fun j X hx hy => by
        have H := hField j X hx hy
        refine ⟨H.1,?_⟩
        have H' := H.2
        change (match (Y j).mode with | .contains => _ | .avoids => _) at H'
        generalize (Y j).mode = mode at H' ⊢
        cases mode <;> exact H')
    have hBd : Real.sqrt (𝔼 o : O i, (B₁ o)^2) ≤ d i := by
      refine hB₁.trans ?_
      change 2*A*(∑ j, (Y j).deviation (b i))/k ≤ _
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVi.2.1 (by positivity)) hk.le).trans_eq ?_
      unfold d k
      ring
    have hQd : Real.sqrt (𝔼 o : O i, (Q₁ o)^2) ≤ q i := by
      refine hQ₁.trans ?_
      let N := (Fintype.card J : ℝ)
      have hN : 0 ≤ N := Nat.cast_nonneg _
      have hNc : N ≤ C*R i := by simpa only [N,J,Fintype.card_fin] using hVi.1
      have hD₁ : 4*A*(∑ j, (Y j).deviation (b i))/k ≤ 4*A*(C*S i)/k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVi.2.1 (by positivity)) hk.le
      have hD₂ : 2*N/(c*c₁*k) ≤ 2*(C*R i)/(c*c₁*k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNc (by norm_num)) (by positivity)
      change N*(4*A*(∑ j, (Y j).deviation (b i))/k+2*N/(c*c₁*k)) ≤ _
      refine ((mul_le_mul_of_nonneg_left (add_le_add hD₁ hD₂) hN).trans
        (mul_le_mul_of_nonneg_right hNc (by positivity))).trans ?_
      unfold q B
      change C*R i*(4*A*(C*S i)/k+2*(C*R i)/(c*c₁*k)) ≤
        (4*A*C^2+2*C^2/(c*c₁))*(R i*S i/k+R i^2/k)
      have hExtra : 0 ≤ (4*A*C^2)*(R i^2/k)+(2*C^2/(c*c₁))*(R i*S i/k) := by positivity
      apply sub_nonneg.mp
      convert hExtra using 1
      field_simp
      <;> ring
    let V (x : Row (D.s.params i).n) := ∑ j, (Y j).value (b i) x
    have hErr (o σ : O i) (u : Fin (f i).count) :
        err i o σ u =
          |V ((chainOfOrders (if noisy then pairRoundingRelabel o σ else o)).row
            ((f i).cutoff (if noisy then pairRoundingRelabel o σ else o) u))-
           V ((chainOfOrders (if noisy then pairRoundingRelabel o σ else o)).row
            (max ((f i).cutoff o u) ((f i).cutoff (pairRoundingRelabel o σ) u)))| := by
      unfold err RoundingFieldSequence.value V
      congr 1
      ring <;> rfl
    change 2*((b i).K+W) ≤ (b i).m at hI
    have hK' : (b i).K+W ≤ (b i).m := by omega
    let G (o _ σ : O i) (u : Fin (f i).count) :=
      if (η+η^(1/4 : ℝ))*scale i o σ u < err i o σ u then (1 : ℝ) else 0
    have hFin : ∀ π σ u, (𝔼 o : O i, G o π σ u) ≤ E η i+4*Real.sqrt η := by
      intro π σ u
      simpa only [G,scale,hErr,pairRoundingRelabel,E] using
        rounding_traversal_envelopes (f i) hfi hm W hK' hCut V B₁ Q₁ (d i) (q i)
          ((Real.sqrt_nonneg _).trans hBd) ((Real.sqrt_nonneg _).trans hQd) hBd hQd hEnv u σ noisy η hη
    have H := pair_rounding_outcome_conditional_le (f i) hfi (p i) hpi G _ hFin
    refine (le_of_eq ?_).trans H
    apply sum_congr rfl
    intro x _
    unfold G w
    split_ifs <;> ring

end WindowRanks
