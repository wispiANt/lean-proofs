module

public import Joined.WindowHomogeneous.FixedAgree
public import Joined.WindowHomogeneous.FixedScores
public import Joined.WindowMerge.ResetFixedGain

@[expose] public section

/-! Lemma 15.2 for the merge of two tests of constant size. -/

open MeasureTheory WindowMerge Set Filter Topology
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The numerical conditions along a sequence. -/
structure SeqOK (N d r : ℕ → ℕ) (a b : ℕ) (v : ∀ k, Fin (N k) → ℝ) (τ H : ℕ → ℝ) : Prop where
  node : ∀ k, NodeOK (N k) (d k) a b (v k) (τ k) (H k)
  rows : ∀ k, N k = r k*d k
  r_top : Tendsto r atTop atTop
  d_top : Tendsto d atTop atTop
  tau : Tendsto τ atTop (𝓝 0)
  H_top : Tendsto H atTop atTop

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
variable {P₁ P₂ : ∀ k, Finset (Fin (N k)) → Prop}

theorem SeqOK.ratio (h : SeqOK N d r a b v τ H) :
    Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun k => ((r k:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.r_top)
  refine h₁.congr fun k => ?_
  have hd : (0:ℝ) < d k := by exact_mod_cast (h.node k).win.d_pos
  rw [h.rows k]; push_cast
  rcases Nat.eq_zero_or_pos (r k) with h₀ | h₀
  · simp [h₀]
  · have : (0:ℝ) < r k := by exact_mod_cast h₀
    field_simp

theorem SeqOK.r_pos (h : SeqOK N d r a b v τ H) (k : ℕ) : 0 < r k := by
  rcases Nat.eq_zero_or_pos (r k) with h₀ | h₀
  · have h₁ := h.rows k
    have h₂ := (h.node k).win.two_le
    rw [h₀,zero_mul] at h₁; omega
  · exact h₀

theorem SeqOK.a_pos (h : SeqOK N d r a b v τ H) : 0 < a := (h.node 0).geo.a_pos
theorem SeqOK.b_pos (h : SeqOK N d r a b v τ H) : 0 < b := (h.node 0).geo.b_pos

theorem SeqOK.window (h : SeqOK N d r a b v τ H) (s t : ℝ) :
    ∀ᶠ k in atTop, s ∈ Ioc (-(a*H k)) (a*H k) ∧ t ∈ Ioc (-(b*H k)) (b*H k) := by
  have ha : (0:ℝ) < a := by exact_mod_cast h.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast h.b_pos
  filter_upwards [(h.H_top.const_mul_atTop ha).eventually_gt_atTop |s|,
    (h.H_top.const_mul_atTop hb).eventually_gt_atTop |t|] with k h₁ h₂
  exact ⟨⟨(abs_lt.mp h₁).1,(abs_lt.mp h₁).2.le⟩,(abs_lt.mp h₂).1,(abs_lt.mp h₂).2.le⟩

theorem SeqOK.err_tendsto (h : SeqOK N d r a b v τ H) :
    Tendsto (fun k => readErr (d k) a b) atTop (𝓝 0) := by
  have ha : (0:ℝ) < a := by exact_mod_cast h.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast h.b_pos
  have hd : Tendsto (fun k => (d k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.d_top
  have k (n : ℕ) (hn : (0:ℝ) < n) :
      Tendsto (fun k => Real.exp (-nodeRate (d k) n/12)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h₁ : Tendsto (fun k => (1/480*(n:ℝ))*(d k:ℝ)) atTop atTop :=
      hd.const_mul_atTop (by positivity)
    refine (tendsto_neg_atTop_atBot.comp h₁).congr fun k => ?_
    unfold nodeRate; simp only [Function.comp]; ring
  have := ((k (a+b) (by push_cast; positivity)).add (k a ha)).add (k b hb)
  simpa [readErr,lev] using this

theorem SeqOK.agree (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (h₁ : ∀ z, Tendsto (fun k => (c₁ k).miss (d k) a z) atTop (𝓝 0))
    (h₂ : ∀ z, Tendsto (fun k => (c₂ k).miss (d k) b z) atTop (𝓝 0)) (s t : ℝ) :
    Tendsto (fun k => (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).real
      {x | ¬((c₁ k).F x.1.2.1 (poolA (h.node k).geo x s) ↔
        NonnegScore (v k) (poolA (h.node k).geo x s))}) atTop (𝓝 0) ∧
    Tendsto (fun k => (pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)).real
      {x | ¬((c₂ k).F x.1.2.2 (poolB (h.node k).geo x s t) ↔
        NonnegScore (v k) (poolB (h.node k).geo x s t))}) atTop (𝓝 0) := by
  have e₁ := (h₁ s).add (h.err_tendsto.const_mul 2)
  have e₂ := (h₂ t).add (h.err_tendsto.const_mul 2)
  simp only [mul_zero,add_zero] at e₁ e₂
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e₁
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [h.window s t] with k hk
    exact (read_agree (h.node k) (c₁ k) (c₂ k) hk.1 hk.2).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e₂
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [h.window s t] with k hk
    exact (read_agree (h.node k) (c₁ k) (c₂ k) hk.1 hk.2).2

set_option maxHeartbeats 1600000 in
/-- **15.2** for the merge of tests of `a` and `b` rows. -/
theorem fixed_gain (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (h₁ : ∀ z, Tendsto (fun k => (c₁ k).miss (d k) a z) atTop (𝓝 0))
    (h₂ : ∀ z, Tendsto (fun k => (c₂ k).miss (d k) b z) atTop (𝓝 0))
    {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M)
    (m₁ : ∀ k, ∫ x, |cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x|^p
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M)
    (m₂ : ∀ k, ∫ x, |cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (-(a*H k)) x|^p
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M) :
    Tendsto (fun k => ((∫ x, (cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x+
        cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x) x)
          ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-
      (∫ x, cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-
      (∫ x, cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (-(a*H k)) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-
      (scoreM (r k) (v k)-scoreJ (r k) (v k))/2)/τ k) atTop (𝓝 0) := by
  let g (k) := (h.node k).geo
  have ha : (0:ℝ) < a := by exact_mod_cast h.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast h.b_pos
  have hm : ((a+b:ℕ):ℝ) = a+b := by push_cast; ring
  have hA (k) := mul_pos ha (h.node k).H_pos
  have hB (k) := mul_pos hb (h.node k).H_pos
  have hmH (k) : ((a+b:ℕ):ℝ)*H k = a*H k+b*H k := by rw [hm]; ring
  let e (k) : MergePos (N k) (d k) a b ≃ Fin (N k) := Classical.choice (g k).pos_order
  have hsz (k) := (g k).facts
  refine reset_fixed_gain (fun k => pairCoin (c₁ k) (c₂ k)) (fun k => pairCoin_nonneg _ _)
    (fun k => pairCoin_sum _ _) (a+b) N d v e (fun k => mergeRows (e k))
    (fun k => mergeRows_mem (e k)) (fun k => by have := hsz k; rw [this.2.2.1]; omega)
    (fun k => by have := hsz k; omega) (fun k => (h.node k).win.d_pos) (fun k => (r k:ℝ)) τ
    (fun k => lev (d k) a b) (fun k => -((a+b:ℕ)*H k)) (fun k => (a+b:ℕ)*H k)
    (fun k => -(a*H k)) (fun k => a*H k) (fun k => -(b*H k)) (fun k => b*H k)
    (1/40*(a+b:ℕ)) p M (by rw [hm]; positivity) hp hM (fun k => by exact_mod_cast h.r_pos k)
    (fun k => by rw [h.rows k]; push_cast; ring) (fun k => (h.node k).centered)
    (fun k => (h.node k).win.norm) h.ratio (fun k => (h.node k).tau_pos)
    (fun k => (h.node k).win.bound) h.tau (fun k => le_of_eq (by unfold lev nodeRate; ring))
    (fun k => mSlot (g k)) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (fun k => ⟨?_,?_,?_,?_⟩) h.window (fun k s hs t ht => ?_)
    (blockVec (leftRows a b)) (blockVec (rightRows a b)) (blockVec_inner blocks_disjoint)
    ?_ ?_ (fun k j y => (c₁ k).F j.2.1 (paddedRow (mSlot (g k) j.1.1) j.1.2 Sum.inl 0 y))
    (fun k j y => (c₂ k).F j.2.2
      (paddedRow (mSlot (g k) j.1.1) j.1.2 (Sum.inr ∘ Sum.inl) 1 y))
    (fun k j => baseLeft (mSlot (g k) j.1) j.2 (v k))
    (fun k j => baseRight (mSlot (g k) j.1) j.2 (v k))
    (fun k j => (h.node k).unmarked j.1) (fun k j x y hxy => ?_) (fun k j x y hxy => ?_)
    (fun k x => ?_) m₁ m₂ (fun z => ?_) (fun z => ?_)
  · linarith [hA k,hB k,hmH k]
  · linarith [hA k,hB k,hmH k]
  · linarith [hA k]
  · linarith [hB k]
  · linarith [hB k,hmH k]
  · linarith [hB k,hmH k]
  · linarith [hmH k]
  · linarith [hmH k]
  · exact ((h.node k).num.clip s t (abs_le.mpr ⟨by linarith [hs.1,hB k,hmH k],by
      linarith [hs.2,hB k,hmH k]⟩) (abs_le.mpr ⟨by linarith [ht.1,hA k,hmH k],by
      linarith [ht.2,hA k,hmH k]⟩)).1
  · intro h₀
    have := blockVec_norm (leftRows a b)
    rw [h₀,left_card,norm_zero] at this; simp at this; linarith
  · intro h₀
    have := blockVec_norm (rightRows a b)
    rw [h₀,right_card,norm_zero] at this; simp at this; linarith
  · exact padded_row_shift (mSlot (g k) j.1.1) j.1.2 _ 0 Sum.inl_injective
      (fun j' i u hj => (mSlot_kind (g k) j.1.1 i u).1.mp ⟨j',hj.symm⟩) (v k) _
      ((c₁ k).shift _) x y hxy
  · exact padded_row_shift (mSlot (g k) j.1.1) j.1.2 _ 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (fun j' i u hj => (mSlot_kind (g k) j.1.1 i u).2.mp ⟨j',hj.symm⟩) (v k) _
      ((c₂ k).shift _) x y hxy
  · exact start_scores (e k) x.1.1.2 (mSlot (g k) x.1.1.1) (mSlot_kind (g k) _) (v k) x.2
  · refine (h.agree c₁ c₂ h₁ h₂ z.1 z.2).1.congr fun k => ?_
    congr 1; ext x
    have := (pool_scores (g k) (v k) x z.1 z.2).1
    simp only [Set.mem_setOf_eq,NonnegScore]
    rw [this]; rfl
  · refine (h.agree c₁ c₂ h₁ h₂ z.1 z.2).2.congr fun k => ?_
    congr 1; ext x
    have := (pool_scores (g k) (v k) x z.1 z.2).2
    simp only [Set.mem_setOf_eq,NonnegScore]
    rw [this]; rfl

end
end WindowHomogeneous
