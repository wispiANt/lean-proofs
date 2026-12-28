module

public import Joined.WindowMerge.ResetMergeLaw

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

variable {K M : ℕ} {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]
  [DecidableEq A] [DecidableEq B] [DecidableEq O]

/-- The middle row gains what A loses at the AB mark and loses what
it sends to O at the BO mark. The displacement of B is z-s. -/
def continuousMiddleRowError {l : ℝ} (v : Fin M → ℝ)
    (x : ContinuousMergeState K M A B O l) (s z : ℝ) : ℝ :=
  let L := continuousMergeEdge (mergeABOrder K A B O) Prod.fst x
  let R := continuousMergeEdge (mergeBOOrder K A B O) Prod.snd x
  continuousChronologicalError (continuousPoolGap v L.1) (continuousPoolGap (-v) L.1) L.2 s -
    continuousChronologicalError (continuousPoolGap v R.1) (continuousPoolGap (-v) R.1) R.2 z

/-- Dependent signed reads in the actual shared reset-Poisson merge.
Both displacement tails are measured under the joint experiment. -/
theorem continuous_reset_merge_gaussian_read
    [Nonempty (PoolPositions K A (B ⊕ (Fin K ⊕ O)) ≃ Fin M)]
    [Nonempty (PoolPositions K B (O ⊕ (Fin K ⊕ A)) ≃ Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (n : ℕ) (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*(n:ℝ) ≤ 1/2)
    (path : Ω → ContinuousMergeState K M A B O l)
    (hLaw : MeasurePreserving path μ (continuousResetMergeLaw v (d/l) l n))
    (S Z : Ω → ℝ) (hSm : Measurable S) (hZm : Measurable Z)
    (hS : ∀ x, |S x| ≤ n) (hZ : ∀ x, |Z x| ≤ n)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hSP : ∀ u ≥ 0, μ {x | u ≤ |S x|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2)))
    (hZP : ∀ u ≥ 0, μ {x | u ≤ |Z x|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2))) :
    let B₀ := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let E := 256*(B₀*(1+D)+D)
    let H := ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
      (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2))))
    (∫⁻ x, ENNReal.ofReal (|continuousMiddleRowError v (path x) (S x) (Z x)|^4) ∂μ) ≤ 8*(H+H) := by
  let L := continuousMergeEdge (M := M) (l := l) (mergeABOrder K A B O) Prod.fst ∘ path
  let R := continuousMergeEdge (M := M) (l := l) (mergeBOOrder K A B O) Prod.snd ∘ path
  have hm := continuous_reset_merge_marginals (K := K) (A := A) (B := B) (O := O)
    v (d/l) l n τ (div_nonneg hd.le hl.le) (Nat.cast_nonneg _) hscore hclip
  have hL := hm.1.comp hLaw
  have hR := hm.2.comp hLaw
  let F (x : Ω) := continuousChronologicalError (continuousPoolGap v (L x).1)
    (continuousPoolGap (-v) (L x).1) (L x).2 (S x)
  let G (x : Ω) := continuousChronologicalError (continuousPoolGap v (R x).1)
    (continuousPoolGap (-v) (R x).1) (R x).2 (Z x)
  have hF := continuous_reset_signed_gaussian_read_on μ v a d τ l hd hl hτ hsmall hscore hnorm hcenter
    n₀ hK hn₀ hpop hcap ha hdτ hvariance n hrateτ hclip L hL S hSm hS C c hC hc hSP
  have hG := continuous_reset_signed_gaussian_read_on μ v a d τ l hd hl hτ hsmall hscore hnorm hcenter
    n₀ hK hn₀ hpop hcap ha hdτ hvariance n hrateτ hclip R hR Z hZm hZ C c hC hc hZP
  have hFm : Measurable F := continuous_signed_read_measurable v L hL.measurable S hSm
  have hGm : Measurable G := continuous_signed_read_measurable v R hR.measurable Z hZm
  have hGn (x : Ω) : |(-G) x| = |G x| := abs_neg _
  simpa only [continuousMiddleRowError,F,G,L,R,Pi.neg_apply,Function.comp_apply,← sub_eq_add_neg] using
    measurable_two_edge_error_fourth μ F (-G) hFm hGm.neg _ _ hF (by simpa only [hGn] using hG)

end
end WindowMerge
