module

public import Joined.WindowMerge.FiniteMeasureMixture

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

variable {K M : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

abbrev ContinuousPoolReference (K M : ℕ) (I O : Type*) (l : ℝ) :=
  Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M

abbrev ContinuousPoolSlots (K : ℕ) {l : ℝ} (n : Fin (⌊l+l⌋₊+1)) :=
  ↥(slotSet K (Finset.range n.val))

abbrev ContinuousPoolState (K M : ℕ) (I O : Type*) (l : ℝ) :=
  Σ z : ContinuousPoolReference K M I O l, ContinuousPoolSlots K z.1 → ℝ

def continuousPoolRefWeight (l : ℝ) (z : ContinuousPoolReference K M I O l) : ℝ :=
  resetCountMass l z.1/(Fintype.card (GridPoolOrders (K := K) (I := I) (O := O) M):ℝ)

def continuousPoolGap (v : Fin M → ℝ) {l : ℝ} (z : ContinuousPoolReference K M I O l)
    (i : ContinuousPoolSlots K z.1) : ℝ := max (poolSlot v i.val.val z.2) 0

def continuousResetPoolLaw (v : Fin M → ℝ) (rate l u : ℝ) :
    Measure (ContinuousPoolState K M I O l) :=
  finitePathMixture (continuousPoolRefWeight l) (fun z =>
    Measure.pi fun i => continuousMarkLaw (rate*continuousPoolGap v z i) u)

private theorem reset_reference_sum (l : ℝ) (f : ContinuousPoolReference K M I O l → ℝ) :
    resetReferenceMean l f = ∑ z, continuousPoolRefWeight l z*f z := by
  rw [Fintype.sum_prod_type]
  simp only [resetReferenceMean,LinearMap.coe_mk,AddHom.coe_mk,referenceMean,poolExpect,one_mul,
    continuousPoolRefWeight]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Exact shell moments of the actual reset-count and ordered mark law. -/
theorem continuous_reset_clip_shell_moment [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (n : ℕ) (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*(n:ℝ) ≤ 1/2)
    (i : Fin (n+1)) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let E := 128*(B*(1+D)+D)
    (∑ z : ContinuousPoolReference K M I O l, ENNReal.ofReal (continuousPoolRefWeight l z)*
        (∫⁻ x, continuousEdgePowerSup (continuousPoolGap v z) i.val 8 x
          ∂(Measure.pi fun j => continuousMarkLaw (d/l*continuousPoolGap v z j) i.val))) ≤
      ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12) := by
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*(d/l)^8*Real.exp (7204*a)
  let E := 128*(B*(1+D)+D)
  let Z := ContinuousPoolReference K M I O l
  let w (z : Z) := continuousPoolRefWeight l z
  let rate := d/l
  let I₀ (z : Z) := ContinuousPoolSlots K z.1
  let δ (z : Z) := continuousPoolGap v z
  let κ (z : Z) (i : I₀ z) := rate*δ z i
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have hw (z : Z) : 0 ≤ w z :=
    div_nonneg (reset_count_mass_nonneg l hl.le z.1) (Nat.cast_nonneg _)
  let W (z : Z) := ∫⁻ x, continuousEdgePowerSup (δ z) i.val 8 x
    ∂(Measure.pi fun k => continuousMarkLaw (κ z k) i.val)
  have hiclip : 2*rate*τ*(i.val:ℝ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)).trans hclip
  have hτ₁ : τ ≤ 1 := hsmall.trans (by norm_num)
  have hFin (z : Z) : W z ≠ ⊤ := by
    have h := continuous_forward_pool_eighth_fixed v τ rate i.val hτ hτ₁ hrate
      (Nat.cast_nonneg _) hrateτ hscore hiclip (slotSet K (Finset.range z.1.val)) z.2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hMain := continuous_pool_error_eighth (K := K) (I := I) (O := O) v a d τ l hd hl hτ hsmall
    hscore hnorm hcenter n₀ hK hn₀ hpop hcap ha hdτ hvariance i.val (Nat.cast_nonneg _) hrateτ hiclip
  change (∑ z, ENNReal.ofReal (w z)*W z) ≤ _
  have hsum : (∑ z, ENNReal.ofReal (w z)*W z) = ENNReal.ofReal (∑ z, w z*(W z).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (hw z) ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun z _ => by
      rw [ENNReal.ofReal_mul (hw z),ENNReal.ofReal_toReal (hFin z)]
  rw [hsum,← reset_reference_sum]
  exact ENNReal.ofReal_le_ofReal hMain


/-- The Gaussian fourth-moment estimate for a positive random read of
the actual reset-Poisson pool. Its tail assumption is unconditional
over the count, label order and marks. -/
theorem continuous_reset_pool_gaussian_read [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (n : ℕ) (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*(n:ℝ) ≤ 1/2)
    (Θ : ContinuousPoolState K M I O l → ℝ) (hΘm : Measurable Θ)
    (hΘ : ∀ z, Θ z ∈ Set.Icc 0 (n:ℝ))
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hP : ∀ u ≥ 0, continuousResetPoolLaw v (d/l) l n {z | u ≤ |Θ z|} ≤
        ENNReal.ofReal (C*Real.exp (-c*u^2))) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let E := 128*(B*(1+D)+D)
    (∫⁻ z, ENNReal.ofReal (|continuousForwardError (continuousPoolGap v z.1) z.2 (Θ z)|^4)
        ∂continuousResetPoolLaw v (d/l) l n) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*(d/l)^8*Real.exp (7204*a)
  let E := 128*(B*(1+D)+D)
  let Z := ContinuousPoolReference K M I O l
  let w (z : Z) := continuousPoolRefWeight l z
  let rate := d/l
  let I₀ (z : Z) := ContinuousPoolSlots K z.1
  let δ (z : Z) := continuousPoolGap v z
  let κ (z : Z) (i : I₀ z) := rate*δ z i
  have hE : 0 ≤ E := by dsimp [E,B,D]; positivity
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have hκ (z : Z) (i : I₀ z) : 0 ≤ κ z i := mul_nonneg hrate (le_max_right _ _)
  have hδ (z : Z) (i : I₀ z) : δ z i ≤ 2*τ := by
    apply max_le _ (by positivity)
    rw [poolSlot,dite_eq_left i.val.isLt]
    have h₁ := le_abs_self (v (z.2 (.inl (.inl i.val))))
    have h₂ := neg_le_abs (v (z.2 (.inr (.inl i.val))))
    linarith only [h₁,h₂,hscore (z.2 (.inl (.inl i.val))),hscore (z.2 (.inr (.inl i.val)))]
  have hcapκ (z : Z) (i : I₀ z) : κ z i*(n:ℝ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ z i) hrate) (Nat.cast_nonneg n)
    change rate*δ z i*(n:ℝ) ≤ 1
    linarith only [hh,hclip]
  have hw (z : Z) : 0 ≤ w z :=
    div_nonneg (reset_count_mass_nonneg l hl.le z.1) (Nat.cast_nonneg _)
  refine finite_mixture_forward_read_fourth I₀ δ κ w n hκ hcapκ Θ hΘm hΘ
    C E c τ hC hE hc hτ.le hP ?_
  intro i
  exact continuous_reset_clip_shell_moment v a d τ l hd hl hτ hsmall hscore hnorm hcenter
    n₀ hK hn₀ hpop hcap ha hdτ hvariance n hrateτ hclip i

end
end WindowMerge
