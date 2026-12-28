module

public import Joined.GainNodes.HomRead
public import Joined.GainNodes.HomSide
public import Joined.GainNodes.SplitSum

@[expose] public section

/-! **The merge of two rows through its paths.** The probability of an event of the split sum and
of the pool at `z` is the same mean over the count as in the pair experiment, at twice the rate and
half the mean count. -/

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

open WindowPair (av LeftCont)

theorem near_left {n : ℕ} (time : Fin n → ℝ) (s : ℝ) :
    ∀ᶠ t in 𝓝[≤] s, ∀ i, time i < t ↔ time i < s := by
  rw [eventually_all]
  intro i
  by_cases h : time i < s
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with t ht
    exact iff_of_true ht h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_false (fun k => h (k.trans_le ht)) h

theorem paddedRow_card {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (hr : Function.Injective row) (k : Fin 3)
    (x : Fin (n+1) → Fin 3) : (paddedRow slot e row k x).card = Fintype.card J := by
  unfold paddedRow
  rw [card_image_of_injective _ (e.injective.comp ((Equiv.injective _).comp hr)),card_univ]

section
variable {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P)
  (e : P ≃ Λ) (row : J → P) (x : Fin (n+1) → StartOneTriple)

theorem splitA_left (s : ℝ) : ∀ᶠ t in 𝓝[≤] s, splitA slot e row x t = splitA slot e row x s :=
  (near_left (fun i => (x i).2.2) s).mono fun _ ht => splitA_congr slot e row ht

theorem splitB_left (z s : ℝ) :
    ∀ᶠ t in 𝓝[≤] s, splitB slot e row x t (z-t) = splitB slot e row x s (z-s) :=
  (near_left (fun i => (x i).2.2) s).mono fun t ht => splitB_congr slot e row ht fun i => by
    rw [show t+(z-t) = z by ring,show s+(z-s) = z by ring]
end

variable {N d k : ℕ} {v : Fin N → ℝ} {τ H R z u : ℝ} {P₁ P₂ E : Finset (Fin N) → Prop}
  {f : Finset (Fin N) → ℝ}

/-- The paths of the two rows. -/
abbrev homX (g : Geo N d 1 1) (r : MRef N d 1 1) (x : Fin (r.1.val+1) → StartOneTriple) : Path N :=
  splitA (mSlot g r.1) r.2 Sum.inl x

abbrev homY (g : Geo N d 1 1) (r : MRef N d 1 1) (x : Fin (r.1.val+1) → StartOneTriple) (z : ℝ) :
    Path N := fun s => splitB (mSlot g r.1) r.2 (Sum.inr ∘ Sum.inl) x s (z-s)

open Classical in
set_option maxHeartbeats 1600000 in
/-- The probability of an event as a mean over the count. -/
theorem mix_obs (h : NodeOK N d 1 1 v τ H) (hk : 3*d+k = N) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (hR : R ≤ u) (hz : |z| ≤ u) (hu : 0 ≤ u) (hL : u ≤ 2*H)
    (hs : 4*(d/lev d 1 1)*τ*u ≤ 1) {Ψ : Path N → Path N → ℝ} (hΨ : Obs R Ψ)
    {S : Set (mSpace N d 1 1 (c₁.C × c₂.C))} (hS : MeasurableSet S)
    (hp : ∀ r : MRef N d 1 1, ∀ᵐ x ∂mPath h.geo v H r,
      ∑ q, pairCoin c₁ c₂ q*(if (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) ∈ S then 1 else 0) =
        Ψ (homX h.geo r x) (homY h.geo r x z)) :
    (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real S =
      ∑ n : Fin (⌊lev d 1 1+lev d 1 1⌋₊+1), resetCountMass (lev d 1 1) n*
        countMean d k Ψ z v (d/lev d 1 1) u n := by
  haveI := h.path_prob
  haveI := h.geo.order
  have hl := h.lev_pos
  have hw (r : MRef N d 1 1 × (c₁.C × c₂.C)) : 0 ≤ mWt _ (pairCoin c₁ c₂) r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg _ hl.le _) (Nat.cast_nonneg _))
      (pairCoin_nonneg _ _ _)
  have hsum : ∑ r : MRef N d 1 1 × (c₁.C × c₂.C), mWt _ (pairCoin c₁ c₂) r = 1 := by
    have := merge_ref_weight_sum (K₁ := pairsOf d 1) (K₂ := pairsOf d 1) (I₁ := InRest d 1)
      (I₂ := InRest d 1) (O₁ := Fin 0) (O₂ := Fin 0) (Z := FarRest N d 1 1) (Λ := Fin N)
      (lev d 1 1)
    rw [Fintype.sum_prod_type]
    simp only [mWt,← Finset.mul_sum,pairCoin_sum,mul_one]
    exact this
  have h₁ := path_mixture_integral (mWt _ (pairCoin c₁ c₂)) (fun r => mPath h.geo v H r.1) hw hsum _
    (ClipBound.test Set.univ (fun x => x ∈ S) hS)
  have h₂ : (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real S =
      ∫ x, (if x ∈ S then (1:ℝ) else 0) ∂WindowHomogeneous.pairLaw h.geo H c₁ c₂ := by
    rw [← integral_indicator_one hS]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [Set.indicator_apply]
  have hsm (r : MRef N d 1 1) (q : c₁.C × c₂.C) : MeasurableSet
      {x : Fin (r.1.val+1) → StartOneTriple | (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) ∈ S} :=
    measurable_sigma_mk_path (r,q) hS
  have h₃ (r : MRef N d 1 1) : ∑ q, mWt _ (pairCoin c₁ c₂) (r,q)*
      ∫ x, (if (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) ∈ S then (1:ℝ) else 0)
        ∂mPath h.geo v H r = resetCountMass (lev d 1 1) r.1/
          Fintype.card (MergePos N d 1 1 ≃ Fin N)*
            ∫ x, Ψ (homX h.geo r x) (homY h.geo r x z) ∂mPath h.geo v H r := by
    rw [← integral_congr_ae (hp r),integral_finsetSum _ fun q _ => ?_,mul_sum]
    · refine sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]; simp only [mWt]; ring
    · exact (Integrable.of_bound (Measurable.ite (hsm r q) measurable_const
        measurable_const).aestronglyMeasurable 1
          (ae_of_all _ fun x => by split_ifs <;> simp)).const_mul _
  rw [h₂]
  refine h₁.trans ?_
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun r _ => h₃ r).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := h.geo.facts
  have f₇ := pairsOf_mul d 1
  have hn : n.val ≤ d := by
    have := n.isLt
    have e : ⌊lev d 1 1+lev d 1 1⌋₊ = 2*d/20 := nodeRate_floor d 2
    omega
  have key := count_side (k := k) hn (mSlot h.geo n) (fun i j => (mSlot_kind h.geo n i j).1)
    (fun i j => (mSlot_kind h.geo n i j).2) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum,Fintype.card_fin]; omega) hΨ (v := v) (τ := τ)
    (div_nonneg (Nat.cast_nonneg d) hl.le) hu (L := ((1+1:ℕ):ℝ)*H) (by push_cast; linarith)
    h.win.bound hs hR hz fun e i o => h.unmarked (n,e) i o
  rw [← key]
  unfold av
  rw [mul_div_assoc',mul_sum,sum_div]
  exact sum_congr rfl fun e _ => by ring

end
end GainNodes
