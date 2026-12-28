module

public import Joined.WindowHomogeneous.FixedCap

@[expose] public section

/-! Lemma 15.3 along a sequence: the capped test of the parent, its mean and its moments. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
variable {P₁ P₂ P : ∀ k, Finset (Fin (N k)) → Prop}

/-- The value of a function changed to `1` at one point. -/
def atPoint (u : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ := if z = u then 1 else f z

theorem atPoint_ae (u : ℝ) (f : ℝ → ℝ) : ∀ᵐ z : ℝ, atPoint u f z = f z := by
  filter_upwards [Measure.ae_ne volume u] with z hz
  exact if_neg hz

theorem atPoint_measurable (u : ℝ) {f : ℝ → ℝ} (hf : Measurable f) : Measurable (atPoint u f) :=
  Measurable.ite (measurableSet_singleton u) measurable_const hf

theorem atPoint_nonneg (u : ℝ) {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) (z : ℝ) : 0 ≤ atPoint u f z := by
  unfold atPoint; split_ifs <;> [norm_num; exact hf z]

/-- The cutoff of the capped test. -/
def capCut (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) (P : ∀ k, Finset (Fin (N k)) → Prop) (θ : ℕ → ℝ)
    (k : ℕ) (x : mSpace (N k) (d k) a b ((c₁ k).C × (c₂ k).C) × Bool) : ℝ :=
  parentClipCutoff (scoreTieTest (parentPass (h.node k) (c₁ k) (c₂ k) (P k) x.1)
    (parentScore (h.node k) (c₁ k) (c₂ k) x.1) (-θ k) x.2) (-(a*H k+b*H k)) (a*H k+b*H k)

set_option maxHeartbeats 3200000 in
theorem fixed_cap_raw (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (h₁ : ∀ z, Tendsto (fun k => (c₁ k).miss (d k) a z) atTop (𝓝 0))
    (h₂ : ∀ z, Tendsto (fun k => (c₂ k).miss (d k) b z) atTop (𝓝 0))
    {p q M : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) (hpq : p < q)
    (m₁ : ∀ k, ∫ x, |cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x|^q
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M)
    (m₂ : ∀ k, ∫ x, |cutB (h.node k).geo (H k) (c₁ k) (c₂ k) 0 x|^q
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M)
    (hP : ∀ k, RightShift (v k) (P k))
    (hbot : ∀ k S, P k S → -((a+b:ℕ):ℝ) ≤ ∑ i ∈ S, v k i)
    (gain err : ℕ → ℝ → ℝ) (g₁ : ∀ k, Measurable (gain k)) (e₁ : ∀ k, Measurable (err k))
    (g₀ : ∀ k z, 0 ≤ gain k z) (e₀ : ∀ k z, 0 ≤ err k z)
    (hi : ∀ k, Integrable fun z => (1+|z|^p)*(gain k z+err k z))
    (hcost : Tendsto (fun k => ∫ z, (1+|z|^p)*(gain k z+err k z)) atTop (𝓝 0))
    (hs : ∀ k, ∀ z ∈ Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k),
      measuredCutoffTail (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))
        (cutS (h.node k).geo (H k) (c₁ k) (c₂ k)) z+(gain k z-err k z) ≤
          poolProb (d k) (a+b) (v k) z (P k))
    (hc : ∀ k, ∀ z ∈ Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k),
      (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).real
        {x | z ≤ cutS (h.node k).geo (H k) (c₁ k) (c₂ k) x ∧
          ¬P k (poolU (h.node k).geo x z)} ≤ err k z) :
    ∃ (θ : ℕ → ℝ) (coin : ℕ → unitInterval),
      let η (k : ℕ) := (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).prod
        (bernoulliMeasure true false (coin k))
      let target (k : ℕ) := (∫ x, cutS (h.node k).geo (H k) (c₁ k) (c₂ k) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))+
          ∫ z in -(a*H k+b*H k)..(a*H k+b*H k), (gain k z-err k z)
      (∀ᶠ k in atTop, -1 ≤ θ k) ∧ (∀ k, Measurable (capCut h c₁ c₂ P θ k)) ∧
      (∀ z, Tendsto (fun k => (η k).real {x | ¬(scoreTieTest
        (parentPass (h.node k) (c₁ k) (c₂ k) (P k) x.1)
        (parentScore (h.node k) (c₁ k) (c₂ k) x.1) (-θ k) x.2 z ↔
          0 ≤ parentScore (h.node k) (c₁ k) (c₂ k) x.1 z)}) atTop (𝓝 0)) ∧
      ∀ᶠ k in atTop, (∫ x, capCut h c₁ c₂ P θ k x ∂η k) = target k ∧
        (∫ x, |capCut h c₁ c₂ P θ k x-target k|^p ∂η k)^(2/p) ≤
          (32*(3+48*Real.exp 4))^2*((a+b:ℕ):ℝ) ∧
        (∫ x, (capCut h c₁ c₂ P θ k x-target k)^2 ∂η k) ≤
          (32*(3+48*Real.exp 4))^2*((a+b:ℕ):ℝ) := by
  let g (k) := (h.node k).geo
  have ha : (0:ℝ) < a := by exact_mod_cast h.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast h.b_pos
  have hm : ((a+b:ℕ):ℝ) = a+b := by push_cast; ring
  have hA (k) := mul_pos ha (h.node k).H_pos
  have hB (k) := mul_pos hb (h.node k).H_pos
  have hmH (k) : ((a+b:ℕ):ℝ)*H k = a*H k+b*H k := by rw [hm]; ring
  haveI hprob (k) := pairLaw_prob (h.node k) (c₁ k) (c₂ k)
  let e (k) : MergePos (N k) (d k) a b ≃ Fin (N k) := Classical.choice (g k).pos_order
  have hsz (k) := (g k).facts
  have hm₁ : (1:ℝ) ≤ ((a+b:ℕ):ℝ) := by exact_mod_cast (by have := h.a_pos; omega : 1 ≤ a+b)
  have hcl (k) (x) : max (-(a*H k)) (min (cutA (g k) (H k) (c₁ k) (c₂ k) x) (a*H k)) =
      cutA (g k) (H k) (c₁ k) (c₂ k) x := by
    have := cutA_mem (h.node k) (c₁ k) (c₂ k) x
    rw [min_eq_left this.2,max_eq_right this.1]
  have hae (k) : ∀ᵐ z : ℝ, (1+|z|^p)*(atPoint (-(a*H k+b*H k)) (gain k) z+
      atPoint (-(a*H k+b*H k)) (err k) z) = (1+|z|^p)*(gain k z+err k z) := by
    filter_upwards [atPoint_ae (-(a*H k+b*H k)) (gain k),atPoint_ae (-(a*H k+b*H k)) (err k)]
      with z k₁ k₂
    rw [k₁,k₂]
  have hint (k) : ∫ z in -(a*H k+b*H k)..(a*H k+b*H k),
      (atPoint (-(a*H k+b*H k)) (gain k) z-atPoint (-(a*H k+b*H k)) (err k) z) =
      ∫ z in -(a*H k+b*H k)..(a*H k+b*H k), (gain k z-err k z) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [atPoint_ae (-(a*H k+b*H k)) (gain k),atPoint_ae (-(a*H k+b*H k)) (err k)]
      with z k₁ k₂ _
    rw [k₁,k₂]
  have hzc {k : ℕ} {z : ℝ} (hz : |z| ≤ a*H k+b*H k) (hne : z ≠ -(a*H k+b*H k)) :
      z ∈ Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k) := by
    rw [hmH k]
    exact ⟨lt_of_le_of_ne (abs_le.mp hz).1 (Ne.symm hne),(abs_le.mp hz).2⟩
  have key := reset_score_cap (fun k => pairCoin (c₁ k) (c₂ k)) (fun k => pairCoin_nonneg _ _)
    (fun k => pairCoin_sum _ _) (a+b) N d v e (fun k => mergeRows (e k))
    (fun k => mergeRows_mem (e k)) (fun k => by have := hsz k; rw [this.2.2.1]; omega)
    (fun k => by have := hsz k; omega) (fun k => (h.node k).win.d_pos) τ
    (fun k => lev (d k) a b) (fun k => -((a+b:ℕ)*H k)) (fun k => (a+b:ℕ)*H k)
    (fun k => -(a*H k)) (fun k => a*H k) (fun k => -(b*H k)) (fun k => b*H k)
    (1/40*(a+b:ℕ)) (by rw [hm]; positivity) (fun k => (h.node k).centered)
    (fun k => (h.node k).win.norm) h.ratio (fun k => (h.node k).tau_pos)
    (fun k => (h.node k).win.bound) h.tau (fun k => le_of_eq (by unfold lev nodeRate; ring))
    (fun k => mSlot (g k)) (fun k => by linarith [hA k,hB k,hmH k])
    (fun k => by linarith [hA k,hB k,hmH k])
    (fun k => ⟨by linarith [hB k,hmH k],by linarith [hB k,hmH k],by linarith [hmH k],
      by linarith [hmH k]⟩) h.window (fun _ => rfl) (fun _ => rfl) (fun k => (hA k).le)
    (fun k => (hB k).le) p (a+b:ℕ) hp hp' hm₁
    (fun k => atPoint (-(a*H k+b*H k)) (gain k)) (fun k => atPoint (-(a*H k+b*H k)) (err k))
    (fun k => scoreValues (v k)) (fun k => atPoint_measurable _ (e₁ k))
    (fun k => atPoint_nonneg _ (e₀ k)) (fun k => atPoint_nonneg _ (g₀ k))
    (fun k => (hi k).congr ((hae k).mono fun _ hz => hz.symm))
    (fun k => atPoint_measurable _ (g₁ k))
    (hcost.congr fun k => integral_congr_ae ((hae k).mono fun _ hz => hz.symm))
    (blockVec (leftRows a b)) (blockVec (rightRows a b)) (blockVec_inner blocks_disjoint)
    (by
      intro h₀
      have := blockVec_norm (leftRows a b)
      rw [h₀,left_card,norm_zero] at this; simp at this; linarith)
    (by
      intro h₀
      have := blockVec_norm (rightRows a b)
      rw [h₀,right_card,norm_zero] at this; simp at this; linarith)
    (by
      rw [blockVec_norm,blockVec_norm,left_card,right_card,
        ← Real.toNNReal_add ha.le hb.le,hm])
    (fun k j y => (c₁ k).F j.2.1 (paddedRow (mSlot (g k) j.1.1) j.1.2 Sum.inl 0 y))
    (fun k j y => (c₂ k).F j.2.2
      (paddedRow (mSlot (g k) j.1.1) j.1.2 (Sum.inr ∘ Sum.inl) 1 y))
    (fun k j => baseLeft (mSlot (g k) j.1) j.2 (v k))
    (fun k j => baseRight (mSlot (g k) j.1) j.2 (v k))
    (fun k j => (h.node k).unmarked j.1)
    (fun k j x y hxy => padded_row_shift (mSlot (g k) j.1.1) j.1.2 _ 0 Sum.inl_injective
      (fun j' i u hj => (mSlot_kind (g k) j.1.1 i u).1.mp ⟨j',hj.symm⟩) (v k) _
      ((c₁ k).shift _) x y hxy)
    (fun k j x y hxy => padded_row_shift (mSlot (g k) j.1.1) j.1.2 _ 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (fun j' i u hj => (mSlot_kind (g k) j.1.1 i u).2.mp ⟨j',hj.symm⟩) (v k) _
      ((c₂ k).shift _) x y hxy)
    (fun k x => start_scores (e k) x.1.1.2 (mSlot (g k) x.1.1.1) (mSlot_kind (g k) _) (v k) x.2)
    (fun z => by
      refine (h.agree c₁ c₂ h₁ h₂ z.1 z.2).1.congr fun k => ?_
      congr 1; ext x
      have := (pool_scores (g k) (v k) x z.1 z.2).1
      simp only [Set.mem_setOf_eq,NonnegScore]
      rw [this]; rfl)
    (fun z => by
      refine (h.agree c₁ c₂ h₁ h₂ z.1 z.2).2.congr fun k => ?_
      congr 1; ext x
      have := (pool_scores (g k) (v k) x z.1 z.2).2
      simp only [Set.mem_setOf_eq,NonnegScore]
      rw [this]; rfl)
    (fun ε hε => (truncated_small (M := M) hpq hε).mono fun D hD => Eventually.of_forall fun k =>
      (truncated_power _ (cut_measurable (h.node k) (c₁ k) (c₂ k)).1
        (fun x => abs_le.mpr (cutA_mem (h.node k) (c₁ k) (c₂ k) x)) hD.1 (by linarith) hpq.le
        (m₁ k)).trans hD.2)
    (fun ε hε => (truncated_small (M := M) hpq hε).mono fun D hD => Eventually.of_forall fun k => by
      have h₀ : max (-(a*H k)) (min 0 (a*H k)) = 0 := by
        rw [min_eq_left (hA k).le,max_eq_right (by linarith [hA k])]
      simp only [h₀]
      exact (truncated_power _ ((cut_measurable (h.node k) (c₁ k) (c₂ k)).2 0)
        (fun x => abs_le.mpr (cutB_mem (h.node k) (c₁ k) (c₂ k) 0 x)) hD.1 (by linarith) hpq.le
        (m₂ k)).trans hD.2)
    (fun k => parentPass (h.node k) (c₁ k) (c₂ k) (P k))
    (fun k => parentScore (h.node k) (c₁ k) (c₂ k))
    (fun k => parentScore_measurable (h.node k) (c₁ k) (c₂ k))
    (fun k => parentPass_antitone (h.node k) (c₁ k) (c₂ k) (hP k))
    (fun k => parentScore_antitone (h.node k) (c₁ k) (c₂ k))
    (fun k => parentPass_event (h.node k) (c₁ k) (c₂ k) (P k))
    (fun k => parentScore_mem (h.node k) (c₁ k) (c₂ k))
    (fun k x z hx => by
      unfold parentScore
      rw [if_neg hx.1]
      exact hbot k _ hx.2)
    (fun k z => by
      filter_upwards [nullSet_ae (h.node k) (c₁ k) (c₂ k)] with x hx
      unfold parentScore
      rw [if_neg hx]
      have k₁ := pool_sum (v := v k) (g k) x z 0
      rw [add_zero] at k₁
      have k₂ := pool_scores (g k) (v k) x z 0
      rw [k₂.1,k₂.2] at k₁
      exact k₁)
    (fun k => score_law (h.node k) (c₁ k) (c₂ k))
    (fun k z hz => ?_) (fun k z hz => ?_)
  · obtain ⟨θ,coin,k₁,k₂,-,k₄,k₅⟩ := key
    refine ⟨θ,coin,k₂ 1 one_pos,fun k => (k₁ k).2.1,k₄,?_⟩
    filter_upwards [k₅] with k hk
    have k₆ := hk.1
    have k₇ := hk.2.2
    have k₈ := hk.2.1
    simp only [hint k] at k₆ k₇ k₈
    have hS : (fun x => cutS (g k) (H k) (c₁ k) (c₂ k) x) = fun x =>
        cutA (g k) (H k) (c₁ k) (c₂ k) x+cutB (g k) (H k) (c₁ k) (c₂ k)
          (max (-(a*H k)) (min (cutA (g k) (H k) (c₁ k) (c₂ k) x) (a*H k))) x := by
      funext x; rw [hcl k x]; rfl
    simp only [show (h.node k).geo = g k from rfl,hS]
    exact ⟨k₆,k₇,k₈⟩
  · have hS : (fun x => cutA (g k) (H k) (c₁ k) (c₂ k) x+cutB (g k) (H k) (c₁ k) (c₂ k)
          (max (-(a*H k)) (min (cutA (g k) (H k) (c₁ k) (c₂ k) x) (a*H k))) x) =
        cutS (g k) (H k) (c₁ k) (c₂ k) := by
      funext x; rw [hcl k x]; rfl
    change measuredCutoffTail (pairLaw (g k) (H k) (c₁ k) (c₂ k))
      (fun x => cutA (g k) (H k) (c₁ k) (c₂ k) x+cutB (g k) (H k) (c₁ k) (c₂ k)
        (max (-(a*H k)) (min (cutA (g k) (H k) (c₁ k) (c₂ k) x) (a*H k))) x) z+_ ≤ _
    rw [hS]
    have hz' : |z| ≤ a*H k+b*H k := hz
    by_cases hne : z = -(a*H k+b*H k)
    · have h₃ : measuredCutoffTail (pairLaw (g k) (H k) (c₁ k) (c₂ k)) (fun x =>
          parentClipCutoff (parentPass (h.node k) (c₁ k) (c₂ k) (P k) x)
            (-(a*H k+b*H k)) (a*H k+b*H k)) z = 1 := by
        unfold measuredCutoffTail
        rw [show {x | z ≤ parentClipCutoff (parentPass (h.node k) (c₁ k) (c₂ k) (P k) x)
          (-(a*H k+b*H k)) (a*H k+b*H k)} = Set.univ from Set.eq_univ_of_forall fun x =>
            hne ▸ (parent_clip_cutoff_mem _ _ _ (by linarith [hA k,hB k])).1]
        exact probReal_univ
      refine le_trans ?_ h₃.ge
      have h₄ : measuredCutoffTail (pairLaw (g k) (H k) (c₁ k) (c₂ k))
        (cutS (g k) (H k) (c₁ k) (c₂ k)) z ≤ 1 := measureReal_le_one
      simp only [atPoint,hne,if_true] at h₄ ⊢
      linarith
    · have hzI := hzc hz' hne
      simp only [atPoint,hne,if_false]
      refine (hs k z hzI).trans (le_of_eq ?_)
      rw [← parent_law (h.node k) (c₁ k) (c₂ k) (hP k) hzI]
      refine measureReal_congr ?_
      filter_upwards [nullSet_ae (h.node k) (c₁ k) (c₂ k)] with x hx
      have hr := (nullSet_spec (h.node k) (c₁ k) (c₂ k)).2.2 x hx
      have he : parentPass (h.node k) (c₁ k) (c₂ k) (P k) x =
          fun t => P k (poolU (h.node k).geo x t) :=
        funext fun t => propext ⟨fun k => k.2,fun k => ⟨hx,k⟩⟩
      change P k (poolU (h.node k).geo x z) ↔ z ≤ parentClipCutoff
        (parentPass (h.node k) (c₁ k) (c₂ k) (P k) x) (-(a*H k+b*H k)) (a*H k+b*H k)
      rw [he]
      rw [hmH k] at hzI
      exact (hr.cut (hP k) hzI).symm
  · have hz' : |z| ≤ a*H k+b*H k := hz
    by_cases hne : z = -(a*H k+b*H k)
    · simp only [atPoint,hne,if_true]
      exact measureReal_le_one (μ := pairLaw (g k) (H k) (c₁ k) (c₂ k))
    · have hzI := hzc hz' hne
      simp only [atPoint,hne,if_false]
      refine le_trans (le_of_eq ?_) (hc k z hzI)
      refine measureReal_congr ?_
      filter_upwards [nullSet_ae (h.node k) (c₁ k) (c₂ k)] with x hx
      change (z ≤ cutA (g k) (H k) (c₁ k) (c₂ k) x+cutB (g k) (H k) (c₁ k) (c₂ k)
        (max (-(a*H k)) (min (cutA (g k) (H k) (c₁ k) (c₂ k) x) (a*H k))) x ∧
          ¬parentPass (h.node k) (c₁ k) (c₂ k) (P k) x z) ↔
        (z ≤ cutA (g k) (H k) (c₁ k) (c₂ k) x+cutB (g k) (H k) (c₁ k) (c₂ k)
          (cutA (g k) (H k) (c₁ k) (c₂ k) x) x ∧ ¬P k (poolU (h.node k).geo x z))
      rw [hcl k x]
      unfold parentPass
      simp only [hx,not_false_eq_true,true_and]

end
end WindowHomogeneous
