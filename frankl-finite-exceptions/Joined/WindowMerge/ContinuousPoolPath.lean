module

public import Joined.WindowMerge.ContinuousMarkLaw
public import Joined.WindowMerge.PoolPathAverage
public import Joined.WindowMerge.SignedPoolPath
public import Joined.WindowMerge.StrictContinuousMoment

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section
set_option maxHeartbeats 500000

universe continuousIndex

/-- The actual forward score error at an arbitrary time, conditionally
on the ordered pairs and their initial orientations. -/
def continuousForwardError {ι : Type continuousIndex} [Fintype ι] (δ : ι → ℝ) (x : ι → ℝ) (s : ℝ) : ℝ :=
  (∑ i, if x i < s then δ i else 0)-s

private theorem continuous_forward_moment_measurable {ι : Type*} [Fintype ι]
    (δ : ι → ℝ) (s : ℝ) (k : ℕ) :
    Measurable fun x => ENNReal.ofReal (|continuousForwardError δ x s|^k) := by
  refine ((continuous_abs.measurable.comp ((Finset.measurable_sum _ fun i _ => ?_).sub measurable_const)).pow_const k).ennreal_ofReal
  exact Measurable.ite ((measurable_pi_apply i) measurableSet_Iio) measurable_const measurable_const

/-- The time supremum of an even-power forward path error. -/
def continuousEdgePowerSup {ι : Type continuousIndex} [Fintype ι]
    (δ : ι → ℝ) (u : ℝ) (k : ℕ) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ s : Set.Icc 0 u, ENNReal.ofReal (|continuousForwardError δ x s|^k)

theorem continuous_edge_power_sup_measurable {ι : Type*} [Fintype ι]
    (δ : ι → ℝ) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : 0 < k) :
    Measurable (continuousEdgePowerSup δ u k) := by
  have he (s : ℝ) (x : ι → ℝ) :
      ENNReal.ofReal (|continuousForwardError δ x s|^k) =
        ENNReal.ofReal (|0+(-1)*s+(∑ i, if x i < s then δ i else 0)|^(k:ℝ)) := by
    rw [Real.rpow_natCast,zero_add,neg_one_mul,continuousForwardError,sub_eq_neg_add]
  have hs (x : ι → ℝ) :
      continuousEdgePowerSup δ u k x =
        ⨆ q : RationalClip 0 u,
          ENNReal.ofReal (|continuousForwardError δ x (rationalClipTime 0 u q)|^k) :=
    strict_path_sup_eq 0 u (-1) k hu (by exact_mod_cast hk) (fun _ => 0)
      (fun x i => x i) (fun _ => δ)
      (fun s x => ENNReal.ofReal (|continuousForwardError δ x s|^k)) he x
  let F (q : RationalClip 0 u) (x : ι → ℝ) :=
    ENNReal.ofReal (|continuousForwardError δ x (rationalClipTime 0 u q)|^k)
  have hEq : continuousEdgePowerSup δ u k = fun x => ⨆ q, F q x := funext hs
  rw [hEq]
  exact Measurable.iSup fun q => continuous_forward_moment_measurable δ (rationalClipTime 0 u q) k

/-- The finite supremum of the forward error on the given grid. -/
def gridForwardErrorMax {ι : Type continuousIndex} [Fintype ι] {n : ℕ} (δ : ι → ℝ)
    (t : Fin (n+1) → ℝ) (b : ι → Fin (n+2)) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' (gridPathFinNonempty n) fun j =>
    |(∑ i, if (b i).val ≤ j.val then δ i else 0)-t j|

/-- Transfer the exact finite-grid moment estimates for independent
marks to a continuous supremum. -/
theorem continuous_forward_error_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ κ : ι → ℝ) (u C : ℝ) (hu : 0 ≤ u) (hκ : ∀ i, 0 ≤ κ i) (hκu : ∀ i, κ i*u ≤ 1)
    (hgrid : ∀ (n : ℕ) (t : Fin (n+1) → ℝ), Monotone t → (∀ j, t j ∈ Set.Icc 0 u) →
      (∑ b : ι → Fin (n+2), (∏ i, gridMarkMass t (κ i) (b i))*(gridForwardErrorMax δ t b)^8) ≤ C) :
    (∫⁻ x, ⨆ s : Set.Icc 0 u, ENNReal.ofReal (|continuousForwardError δ x s|^8)
      ∂(Measure.pi fun i : ι => continuousMarkLaw (κ i) u)) ≤ ENNReal.ofReal C := by
  classical
  let μ := Measure.pi fun i : ι => continuousMarkLaw (κ i) u
  let F (s : ℝ) (x : ι → ℝ) := ENNReal.ofReal (|continuousForwardError δ x s|^8)
  change (∫⁻ x, ⨆ s : Set.Icc 0 u, F s x ∂μ) ≤ ENNReal.ofReal C
  apply strict_path_continuous_moment_of_grid μ 0 u (-1) 8 hu (by norm_num)
    (fun _ => 0) (fun x i => x i) (fun _ => δ) F
    (fun s x => by
      have he (z : ℝ) : z^(8:ℝ) = z^(8:ℕ) := by exact_mod_cast Real.rpow_natCast z 8
      simp only [F,continuousForwardError,he,zero_add,neg_one_mul]
      rw [sub_eq_neg_add])
    (fun s => continuous_forward_moment_measurable δ s 8)
  intro n t ht htClip
  have ht0 (j : Fin (n+1)) : 0 ≤ t j := (htClip j).1
  have ht1 (j : Fin (n+1)) : t j ≤ u := (htClip j).2
  let M₀ := gridForwardErrorMax δ t
  have hM (x : ι → ℝ) :
      (⨆ j, F (t j) x) ≤ ENNReal.ofReal ((M₀ (fun i => continuousMarkBin t (x i)))^8) := by
    refine iSup_le fun j => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ _)
    have hh (i : ι) := continuous_mark_bin_iff t ht (x i) j
    simp only [continuousForwardError,← hh]
    exact Finset.le_sup' (fun k => |(∑ i : ι, if (continuousMarkBin t (x i)).val ≤ k.val then δ i else 0)-t k|)
      (Finset.mem_univ j)
  refine (lintegral_mono hM).trans ?_
  change (∫⁻ x, ENNReal.ofReal ((M₀ (fun i => continuousMarkBin t (x i)))^8) ∂μ) ≤ _
  rw [continuous_mark_product_grid_lintegral t ht κ u hκ hu hκu ht0 ht1
    (fun b => ENNReal.ofReal ((M₀ b)^8))]
  have hprob (b : ι → Fin (n+2)) : 0 ≤ ∏ i, gridMarkMass t (κ i) (b i) :=
    Finset.prod_nonneg fun i _ => grid_mark_mass_nonneg t (κ i) (hκ i) ht ht0
      (fun j => (mul_le_mul_of_nonneg_left (ht1 j) (hκ i)).trans (hκu i)) _
  have hsum : (∑ b, ENNReal.ofReal ((M₀ b)^8)*ENNReal.ofReal (∏ i, gridMarkMass t (κ i) (b i))) =
      ENNReal.ofReal (∑ b, (∏ i, gridMarkMass t (κ i) (b i))*(M₀ b)^8) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hprob b) (by positivity))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm,ENNReal.ofReal_mul (hprob b)]
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal (hgrid n t ht htClip)

private theorem grid_forward_error_max_eq {K M n : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (t : Fin (n+1) → ℝ) (b : S → Fin (n+2)) :
    (Finset.univ : Finset (Fin (n+1))).sup' (gridPathFinNonempty n)
      (fun j => |(∑ z ∈ referencePool p, v z)-(∑ z ∈ gridForwardPool v S p j b, v z)-t j|) =
      gridForwardErrorMax (fun i : S => max (poolSlot v i.val.val p) 0) t b := by
  have he (j : Fin (n+1)) := grid_forward_pool_score v S p j b
  simp only [he,gridForwardErrorMax,mul_ite,mul_one,mul_zero]

/-- The positive-direction path bound on the continuous clipped
experiment, after conditioning on the initial ordering and count. -/
theorem continuous_forward_pool_eighth_fixed {K M : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (v : Fin M → ℝ) (τ rate u : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hrate : 0 ≤ rate) (hu : 0 ≤ u) (hrateτ : 2*rate*τ ≤ 1) (hscore : ∀ x, |v x| ≤ τ)
    (hclip : 2*rate*τ*u ≤ 1/2) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) :
    let δ (i : S) := max (poolSlot v i.val.val p) 0
    let A := rate*(∑ i, (δ i)^2)
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    (∫⁻ x, ⨆ s : Set.Icc 0 u, ENNReal.ofReal (|continuousForwardError δ x s|^8)
      ∂(Measure.pi fun i : S => continuousMarkLaw (rate*δ i) u)) ≤
      ENNReal.ofReal (128*(1+u)^12*(B*τ^4*(1+(A-1)^8)+(A-1)^8)) := by
  classical
  let δ (i : S) := max (poolSlot v i.val.val p) 0
  let κ (i : S) := rate*δ i
  let A := rate*(∑ i, (δ i)^2)
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let C := 128*(1+u)^12*(B*τ^4*(1+(A-1)^8)+(A-1)^8)
  have hδ (i : S) : δ i ≤ 2*τ := by
    refine max_le ?_ (by positivity)
    let x := p (Sum.inl (Sum.inl i.val))
    let y := p (Sum.inr (Sum.inl i.val))
    rw [poolSlot,dite_eq_left i.val.isLt]
    change v x-v y ≤ 2*τ
    linarith only [hscore x,hscore y,le_abs_self (v x),neg_le_abs (v y)]
  have hκ (i : S) : 0 ≤ κ i := mul_nonneg hrate (le_max_right _ _)
  have hκu (i : S) : κ i*u ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ i) hrate) hu
    change rate*δ i*u ≤ 1
    linarith only [h,hclip]
  have hb : ∀ (n : ℕ) (t : Fin (n+1) → ℝ), Monotone t → (∀ j, t j ∈ Set.Icc 0 u) →
      (∑ b : S → Fin (n+2), (∏ i, gridMarkMass t (κ i) (b i))*(gridForwardErrorMax δ t b)^8) ≤ C := by
    intro n t ht htClip
    have ht0 (j : Fin (n+1)) : 0 ≤ t j := (htClip j).1
    have ht1 : t (Fin.last n) ≤ u := (htClip (Fin.last n)).2
    have htκ : 2*rate*τ*t (Fin.last n) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left ht1 (by positivity)).trans hclip
    have h := grid_forward_pool_eighth_fixed v τ rate hτ hτ1 hrate hrateτ hscore
      n t ht ht0 htκ S p
    dsimp only at h
    have he :
        (∑ b : S → Fin (n+2), (∏ i, gridMarkMass t (κ i) (b i))*(gridForwardErrorMax δ t b)^8) =
          ∑ b : S → Fin (n+2), (∏ i, gridMarkMass t (κ i) (b i)) *
            ((Finset.univ : Finset (Fin (n+1))).sup' (gridPathFinNonempty n)
              (fun j => |(∑ z ∈ referencePool p, v z)-(∑ z ∈ gridForwardPool v S p j b, v z)-t j|))^8 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [grid_forward_error_max_eq v S p t b]
    have hh : (∑ b : S → Fin (n+2), (∏ i, gridMarkMass t (κ i) (b i))*(gridForwardErrorMax δ t b)^8) ≤
        128*(1+t (Fin.last n))^12*(B*τ^4*(1+(A-1)^8)+(A-1)^8) := by
      rw [he]
      exact h
    have hcoef : (1+t (Fin.last n))^12 ≤ (1+u)^12 :=
      pow_le_pow_left₀ (by linarith only [ht0 (Fin.last n)]) (show 1+t (Fin.last n) ≤ 1+u by linarith only [ht1]) 12
    have hpoly : 0 ≤ B*τ^4*(1+(A-1)^8)+(A-1)^8 := by dsimp only [B]; positivity
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hpoly)
  exact continuous_forward_error_transfer δ κ u C hu hκ hκu hb


variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

/-- The expectation of the continuous forward score error after drawing
the reset count and the uniform ordered labels. -/
def continuousPoolErrorMoment {M : ℕ} (v : Fin M → ℝ)
    (rate l u : ℝ) (q : ℕ) : ℝ :=
  resetReferenceMean (K := K) (I := I) (O := O) l
    (fun z : Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M =>
      let S := slotSet K (Finset.range z.1.val)
      let δ (i : S) := max (poolSlot v i.val.val z.2) 0
      (∫⁻ x, ⨆ s : Set.Icc 0 u, ENNReal.ofReal (|continuousForwardError δ x s|^q)
        ∂(Measure.pi fun i : S => continuousMarkLaw (rate*δ i) u)).toReal)

/-- Uniform eighth-moment path bound on a real interval for the
reset-Poisson pool with its continuous marks. -/
theorem continuous_pool_error_eighth {M : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (u : ℝ) (hu : 0 ≤ u)
    (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*u ≤ 1/2) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    continuousPoolErrorMoment (K := K) (I := I) (O := O) v (d/l) l u 8 ≤
      128*(B*(1+D)+D)*τ^4*(1+u)^12 := by
  dsimp only
  let Z := Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M
  let rate := d/l
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*rate^8*Real.exp (7204*a)
  let A (z : Z) := rate*(∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)
  let E (z : Z) := (A z-1)^8
  have hτ1 : τ ≤ 1 := hsmall.trans (by norm_num)
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hτ84 : τ^8 ≤ τ^4 := by
    have h := pow_le_one₀ hτ.le hτ1 (n := 4)
    calc
      _ = τ^4*τ^4 := by ring
      _ ≤ τ^4*1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := mul_one _
  have hτ81 : τ^8 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have hE : resetReferenceMean l E ≤ D*τ^8 :=
    reset_pool_drift_eighth v a d τ l hd hl hτ hsmall hscore hnorm hcenter
      n₀ hK hn₀ hpop hcap ha hdτ hvariance
  unfold continuousPoolErrorMoment
  refine (reset_reference_mono l hl.le _
    (fun z : Z => 128*(1+u)^12*(B*τ^4*(1+E z)+E z)) ?_).trans ?_
  · intro z
    let S := slotSet K (Finset.range z.1.val)
    have hS : Finset.range z.1.val ⊆ Finset.range K :=
      Finset.range_subset_range.mpr ((Nat.le_of_lt_succ z.1.isLt).trans hK)
    have hsum : (∑ i : S, (max (poolSlot v i.val.val z.2) 0)^2) =
        ∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2 := by
      change (∑ i : S, (fun j : Fin K => (max (poolSlot v j.val z.2) 0)^2) i.val) = _
      calc
        _ = ∑ j ∈ S, (max (poolSlot v j.val z.2) 0)^2 :=
          Finset.sum_coe_sort S (fun j : Fin K => (max (poolSlot v j.val z.2) 0)^2)
        _ = _ := by
          conv_rhs => rw [← slotSet_map hS, Finset.sum_map]
          rfl
    have h := continuous_forward_pool_eighth_fixed v τ rate u hτ hτ1 hrate hu hrateτ hscore hclip S z.2
    dsimp only at h
    rw [hsum] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))
  · let W := 128*(1+u)^12
    have hf : (fun z : Z => 128*(1+u)^12*(B*τ^4*(1+E z)+E z)) =
        W • ((B*τ^4) • ((fun _ : Z => 1)+E)+E) := by
      funext z
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,W]
    rw [hf]
    rw [map_smul,map_add,map_smul,map_add,reset_reference_const,smul_eq_mul,smul_eq_mul]
    have hEa : resetReferenceMean l E ≤ D := hE.trans
      ((mul_le_mul_of_nonneg_left hτ81 hD).trans_eq (mul_one _))
    have hEb : resetReferenceMean l E ≤ D*τ^4 := hE.trans
      (mul_le_mul_of_nonneg_left hτ84 hD)
    have h := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hEa)
        (mul_nonneg hB (show 0 ≤ τ^4 by positivity))) hEb
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ W by dsimp [W]; positivity)).trans_eq ?_
    dsimp [W,B,D,rate]
    ring
end
end WindowMerge
