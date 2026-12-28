module

public import Joined.WindowHomogeneous.FixedInduct
public import Joined.WindowHomogeneous.SplitPass

@[expose] public section

/-! A node without gain at constant size: a successful split ending at `z` gives a pool that passes
the parent test, outside the bad event and the events that a child fails near its bottom. -/

open MeasureTheory WindowMerge Set Filter Topology
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H z : ℝ} {P₁ P₂ P Bad : Finset (Fin N) → Prop}

set_option maxHeartbeats 1600000 in
/-- The law of the parent pool, for every event. -/
theorem pool_law (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (E : Finset (Fin N) → Prop) (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    (pairLaw h.geo H c₁ c₂).real {x | E (poolU h.geo x z)} = poolProb d (a+b) v z E := by
  classical
  have g := h.geo
  haveI := g.order
  haveI := g.neL
  haveI := g.neR
  haveI := h.path_prob
  have hp := h.range_nonneg
  have hl := h.lev_pos
  have hk := chronological_aggregate_marginal (K := pairsOf d (a+b)) (I := InRest d (a+b))
    (O := OutRest N d (a+b)) v (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) z (lev d a b)
    (fun S => if E S then (1:ℝ) else 0)
    (slotA (pairsOf d a) (InRest d a)) (slotA (pairsOf d b) (InRest d b))
    (fun i => .inl (slotA (pairsOf d a) (Fin 0) i)) (slotA_inj' g.floor_lt)
    (slotA_inj' g.floor_lt')
    (fun _ hx _ hy h => slotA_inj' (I := Fin 0) g.floor_lt hx hy (Sum.inl_injective h)) hl
    (div_nonneg (Nat.cast_nonneg _) hl.le) (by linarith) hp.le hz.1.le hz.2
    (by unfold lev; rw [nodeRate_floor]; have := pairsOf_mul d (a+b); omega) h.num.jump
    g.cards.1 g.cards.2 0
  simp only [sub_zero] at hk
  rw [rate_tilt hl z] at hk
  have hw (r : MRef N d a b × (c₁.C × c₂.C)) : 0 ≤ mWt _ (pairCoin c₁ c₂) r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg _ hl.le _) (Nat.cast_nonneg _))
      (pairCoin_nonneg _ _ _)
  have hsum : ∑ r : MRef N d a b × (c₁.C × c₂.C), mWt _ (pairCoin c₁ c₂) r = 1 := by
    have := merge_ref_weight_sum (K₁ := pairsOf d a) (K₂ := pairsOf d b) (I₁ := InRest d a)
      (I₂ := InRest d b) (O₁ := Fin 0) (O₂ := Fin 0) (Z := FarRest N d a b) (Λ := Fin N)
      (lev d a b)
    rw [Fintype.sum_prod_type]
    simp only [mWt,← Finset.mul_sum,pairCoin_sum,mul_one]
    exact this
  have hE : MeasurableSet {x : mSpace N d a b (c₁.C × c₂.C) | E (poolU g x z)} :=
    poolU_event g z E
  have h₁ := path_mixture_integral (mWt _ (pairCoin c₁ c₂)) (fun r => mPath g v H r.1) hw hsum _
    (ClipBound.test univ (fun x => E (poolU g x z)) hE)
  have h₂ : (pairLaw g H c₁ c₂).real {x | E (poolU g x z)} =
      ∫ x, (if E (poolU g x z) then (1:ℝ) else 0) ∂pairLaw g H c₁ c₂ := by
    have := integral_indicator_one (μ := pairLaw g H c₁ c₂) hE
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [indicator_apply]
  rw [h₂]
  refine h₁.trans (Eq.trans ?_ hk)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h₃ (c : ℝ) : ∑ x : c₁.C × c₂.C, mWt _ (pairCoin c₁ c₂) (r,x)*c =
      resetCountMass (lev d a b) r.1/Fintype.card (MergePos N d a b ≃ Fin N)*c := by
    rw [← Finset.sum_mul]
    simp only [mWt,← Finset.mul_sum,pairCoin_sum,mul_one]
  exact h₃ (∫ x, (if E (splitU (mSlot g r.1) r.2 Sum.inl (Sum.inr ∘ Sum.inl) x z) then (1:ℝ)
    else 0) ∂mPath g v H r)

set_option maxHeartbeats 800000 in
theorem split_ae (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hQ : ∀ S T, Disjoint S T → P₁ S → P₂ T → P (S ∪ T) ∨ Bad (S ∪ T))
    (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    ∀ᵐ x ∂pairLaw h.geo H c₁ c₂, z ≤ cutS h.geo H c₁ c₂ x →
      (P (poolU h.geo x z) ∨ Bad (poolU h.geo x z)) ∨
        cutA h.geo H c₁ c₂ x < -(a*H)/2 ∨ (z- -(b*H) ∈ Icc (-(a*H)) (a*H) ∧
          cutB h.geo H c₁ c₂ (z- -(b*H)) x < -(b*H)/2) := by
  have g := h.geo
  have ha : (0:ℝ) < a*H := mul_pos (by exact_mod_cast g.a_pos) h.H_pos
  have hb : (0:ℝ) < b*H := mul_pos (by exact_mod_cast g.b_pos) h.H_pos
  have hp := h.range_nonneg
  have hmH : ((a+b:ℕ):ℝ)*H = a*H+b*H := by push_cast; ring
  refine mixture_support _ _ _ fun r => ?_
  have k := split_pass (mSlot g r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) Sum.inl_injective
    (Sum.inr_injective.comp Sum.inl_injective)
    (fun j i u hj => (mSlot_kind g _ i u).1.mp ⟨j,hj.symm⟩)
    (fun j i u hj => (mSlot_kind g _ i u).2.mp ⟨j,hj.symm⟩)
    (fun i => by obtain ⟨j,hj⟩ := (mSlot_kind g r.1.1 i 0).1.mpr rfl; exact ⟨j,hj.symm⟩)
    (fun i => by obtain ⟨j,hj⟩ := (mSlot_kind g r.1.1 i 1).2.mpr rfl; exact ⟨j,hj.symm⟩)
    (fun i j h => by cases h) v (c₁.F r.2.1) (c₂.F r.2.2) (fun S => P S ∨ Bad S)
    (c₁.shift _) (c₂.shift _)
    (fun S T hST hS hT => hQ S T hST (c₁.cert _ S hS) (c₂.cert _ T hT))
    (κ := d/lev d a b) (L := -((a+b:ℕ)*H)) (R := (a+b:ℕ)*H) (lo := -(a*H)) (hi := a*H)
    (c := -(b*H)) (d := b*H) (lo' := -(a*H)/2) (c' := -(b*H)/2) (by linarith) (by linarith)
    (by linarith) (div_nonneg (Nat.cast_nonneg _) h.lev_pos.le) (by linarith) (by linarith)
    (h.unmarked r.1)
  filter_upwards [k] with x hx hzS
  exact hx z (by linarith [hz.1]) hzS

/-- The parent of a node with `P₁ + P₂ → P` off a bad event of probability `O(τ⁴)` at the bottom
fails there with probability `O(τ⁴)`. This does not use the gains, so it holds at every node. -/
theorem plain_fail {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
    {P₁ P₂ P Bad : ∀ k, Finset (Fin (N k)) → Prop} (h : SeqOK N d r a b v τ H)
    {c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)} {c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)}
    (f₁ : FailSmall d τ H a c₁) (f₂ : FailSmall d τ H b c₂) (hP : ∀ k, RightShift (v k) (P k))
    (hQ : ∀ k S T, Disjoint S T → P₁ k S → P₂ k T → P k (S ∪ T) ∨ Bad k (S ∪ T))
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      poolProb (d k) (a+b) (v k) (-((a+b:ℕ)*H k)/2) (Bad k) ≤ C*(τ k)^4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      1-poolProb (d k) (a+b) (v k) (-((a+b:ℕ)*H k)/2) (P k) ≤ C*(τ k)^4 := by
  obtain ⟨C₁,p₁,q₁⟩ := f₁
  obtain ⟨C₂,p₂,q₂⟩ := f₂
  obtain ⟨C₃,p₃,q₃⟩ := hB
  refine ⟨C₁+C₂+C₃+8,by linarith,?_⟩
  filter_upwards [q₁,q₂,q₃,h.err_small] with k w₁ w₂ w₃ w₄
  have hr := (h.node k).range_nonneg
  have := plain_bottom (h.node k) (c₁ k) (c₂ k) (hP k) (hQ k)
    (pool_law (h.node k) (c₁ k) (c₂ k) (Bad k) ⟨by linarith,by linarith⟩).le
  linarith

/-- The error of a node without gain. -/
def plainErr (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (Bad : Finset (Fin N) → Prop)
    (d a b : ℕ) (H z : ℝ) : ℝ :=
  poolProb d (a+b) v z Bad+(1-c₁.pass d a (-(a*H)/2))+(1-c₂.pass d b (-(b*H)/2))+
    2*readErr d a b

/-- The coupling condition of 15.3 for a node without gain. -/
theorem plain_couple (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hQ : ∀ S T, Disjoint S T → P₁ S → P₂ T → P (S ∪ T) ∨ Bad (S ∪ T))
    (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    (pairLaw h.geo H c₁ c₂).real {x | z ≤ cutS h.geo H c₁ c₂ x ∧ ¬P (poolU h.geo x z)} ≤
      plainErr c₁ c₂ Bad d a b H z := by
  haveI := pairLaw_prob h c₁ c₂
  have ha : (0:ℝ) < a*H := mul_pos (by exact_mod_cast h.geo.a_pos) h.H_pos
  have hb : (0:ℝ) < b*H := mul_pos (by exact_mod_cast h.geo.b_pos) h.H_pos
  have m := cut_measurable h c₁ c₂
  have t := cut_tails h c₁ c₂
  have low {X : mSpace N d a b (c₁.C × c₂.C) → ℝ} (hX : Measurable X) (w : ℝ) :
      (pairLaw h.geo H c₁ c₂).real {x | X x < w} =
        1-measuredCutoffTail (pairLaw h.geo H c₁ c₂) X w := by
    have := probReal_compl_eq_one_sub (μ := pairLaw h.geo H c₁ c₂)
      (hX (measurableSet_Ici (a := w)))
    rw [← show ({x | X x < w} : Set _) = (X ⁻¹' Ici w)ᶜ by ext x; simp] at this
    exact this
  have k₁ : (pairLaw h.geo H c₁ c₂).real {x | cutA h.geo H c₁ c₂ x < -(a*H)/2} ≤
      1-c₁.pass d a (-(a*H)/2)+readErr d a b := by
    rw [low m.1]
    linarith [(abs_le.mp (t.1 (-(a*H)/2) ⟨by linarith,by linarith⟩)).1]
  have k₂ : (pairLaw h.geo H c₁ c₂).real {x | z- -(b*H) ∈ Icc (-(a*H)) (a*H) ∧
      cutB h.geo H c₁ c₂ (z- -(b*H)) x < -(b*H)/2} ≤
      1-c₂.pass d b (-(b*H)/2)+readErr d a b := by
    by_cases hs : z- -(b*H) ∈ Icc (-(a*H)) (a*H)
    · simp only [hs,true_and]
      rw [low (m.2 _)]
      linarith [(abs_le.mp (t.2 _ hs (-(b*H)/2) ⟨by linarith,by linarith⟩)).1]
    · simp only [hs,false_and,setOf_false,measureReal_empty]
      have h₀ : 0 ≤ readErr d a b := by unfold readErr; positivity
      have hsz : 5*(b*d) ≤ 3*N := by have := h.geo.facts; omega
      have := c₂.pass_le_one h.win h.geo.b_pos hsz (z := -(b*H)/2)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
      linarith
  have k₃ : (pairLaw h.geo H c₁ c₂).real {x | z ≤ cutS h.geo H c₁ c₂ x ∧
      ¬P (poolU h.geo x z)} ≤ (pairLaw h.geo H c₁ c₂).real ({x | Bad (poolU h.geo x z)} ∪
        ({x | cutA h.geo H c₁ c₂ x < -(a*H)/2} ∪ {x | z- -(b*H) ∈ Icc (-(a*H)) (a*H) ∧
          cutB h.geo H c₁ c₂ (z- -(b*H)) x < -(b*H)/2})) := by
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [split_ae h c₁ c₂ hQ hz] with x hx hk
    rcases hx hk.1 with (h₁ | h₁) | h₁ | h₁
    · exact absurd h₁ hk.2
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr h₁)
  have k₄ := measureReal_union_le (μ := pairLaw h.geo H c₁ c₂) {x | Bad (poolU h.geo x z)}
    ({x | cutA h.geo H c₁ c₂ x < -(a*H)/2} ∪ {x | z- -(b*H) ∈ Icc (-(a*H)) (a*H) ∧
      cutB h.geo H c₁ c₂ (z- -(b*H)) x < -(b*H)/2})
  have k₅ := measureReal_union_le (μ := pairLaw h.geo H c₁ c₂)
    {x | cutA h.geo H c₁ c₂ x < -(a*H)/2} {x | z- -(b*H) ∈ Icc (-(a*H)) (a*H) ∧
      cutB h.geo H c₁ c₂ (z- -(b*H)) x < -(b*H)/2}
  rw [pool_law h c₁ c₂ Bad hz] at k₄
  unfold plainErr
  linarith

/-- The survival condition of 15.3 for a node without gain. -/
theorem plain_survive (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hQ : ∀ S T, Disjoint S T → P₁ S → P₂ T → P (S ∪ T) ∨ Bad (S ∪ T))
    (hz : z ∈ Ioc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :
    measuredCutoffTail (pairLaw h.geo H c₁ c₂) (cutS h.geo H c₁ c₂) z-
      plainErr c₁ c₂ Bad d a b H z ≤ poolProb d (a+b) v z P := by
  haveI := pairLaw_prob h c₁ c₂
  have k₁ := plain_couple h c₁ c₂ hQ hz
  rw [← pool_law h c₁ c₂ P hz]
  have k₂ := measureReal_union_le (μ := pairLaw h.geo H c₁ c₂)
    {x | z ≤ cutS h.geo H c₁ c₂ x ∧ ¬P (poolU h.geo x z)} {x | P (poolU h.geo x z)}
  have k₃ : measuredCutoffTail (pairLaw h.geo H c₁ c₂) (cutS h.geo H c₁ c₂) z ≤
      (pairLaw h.geo H c₁ c₂).real ({x | z ≤ cutS h.geo H c₁ c₂ x ∧ ¬P (poolU h.geo x z)} ∪
        {x | P (poolU h.geo x z)}) := by
    refine measureReal_mono fun x hx => ?_
    by_cases hP : P (poolU h.geo x z)
    · exact Or.inr hP
    · exact Or.inl ⟨hx,hP⟩
  linarith

end
end WindowHomogeneous
