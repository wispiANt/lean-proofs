module

public import Joined.GainNodes.HomObs
public import Joined.GainNodes.PairRead

@[expose] public section

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d k : ℕ} {v : Fin N → ℝ} {τ H R z u : ℝ} {P₁ P₂ E : Finset (Fin N) → Prop}
  {f : Finset (Fin N) → ℝ}

open Classical in
/-- The coin of a row test `f`: its mean on every row is `f`. -/
def RowCoin {P : Finset (Fin N) → Prop} (c : CoinTest N v P) (d : ℕ) (f : Finset (Fin N) → ℝ) :
    Prop := ∀ U : Finset (Fin N), U.card = d → ∑ q, c.α q*(if c.F q U then 1 else 0) = f U

/-- A test with values in `[0,1]` that increases with the labels. -/
structure RowTest (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) : Prop where
  range : ∀ U, 0 ≤ f U ∧ f U ≤ 1
  shift : ∀ θ, RightShift v fun U => θ ≤ f U

theorem RowTest.up (h : RowTest v f) (d : ℕ) : ShiftUp d v f :=
  fun U _ x hx y hy hxy => h.shift (f U) U x y hx hy hxy le_rfl

/-- The split sum on `[-R,R]`. -/
def winS (g : Geo N d 1 1) (R : ℝ) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (x : mSpace N d 1 1 (c₁.C × c₂.C)) : ℝ := sumOn g R (c₁.F x.1.2.1) (c₂.F x.1.2.2) x

theorem winS_measurable (g : Geo N d 1 1) (hR : 0 ≤ R) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) : Measurable (winS g R c₁ c₂) := by
  refine (measurable_sigma_path_iff _).2 fun r => ?_
  have k := actual_clip_pair_measurable
    (fun y => c₁.F r.2.1 (paddedRow (mSlot g r.1.1) r.1.2 Sum.inl 0 y))
    (fun y => c₂.F r.2.2 (paddedRow (mSlot g r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1 y))
    (-R) R (-R) R (by linarith) (by linarith)
  exact k.1.add (k.2 _ k.1).2

theorem winS_full (g : Geo N d 1 1) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (x : mSpace N d 1 1 (c₁.C × c₂.C)) : winS g H c₁ c₂ x = WindowHomogeneous.cutS g H c₁ c₂ x := by
  unfold winS sumOn WindowHomogeneous.cutS WindowHomogeneous.cutA WindowHomogeneous.cutB
  simp only [Nat.cast_one,one_mul]

open Classical in
theorem hom_split (h : NodeOK N d 1 1 v τ H) (hk : 3*d+k = N) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (k₁ : RowCoin c₁ d f) (k₂ : RowCoin c₂ d f) (hf : RowTest v f)
    (h₀ : 0 ≤ R) (hR : R ≤ u) (hz : |z| ≤ u) (hL : u ≤ 2*H) (hs : 4*(d/lev d 1 1)*τ*u ≤ 1) :
    (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ winS h.geo R c₁ c₂ x ∧ E (poolU h.geo x z)} =
      ∑ n : Fin (⌊lev d 1 1+lev d 1 1⌋₊+1), resetCountMass (lev d 1 1) n*
        countMean d k (splitObs E R z f) z v (d/lev d 1 1) u n := by
  refine mix_obs h hk c₁ c₂ hR hz (h₀.trans hR) hL hs (splitObs_obs h₀ hf.range E z)
    ((measurableSet_le measurable_const (winS_measurable h.geo h₀ c₁ c₂)).inter
      (poolU_event h.geo z E)) fun r => ?_
  have hx : ∀ᵐ x ∂mPath h.geo v H r, ∀ q : c₁.C × c₂.C,
      Reg (C := c₁.C × c₂.C) h.geo v ⟨(r,q),x⟩ := by
    rw [eventually_all]; exact fun q => reg_path h (r,q)
  filter_upwards [hx] with x hx
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := h.geo.facts
  have f₇ := pairsOf_mul d 1
  have hU (q : c₁.C × c₂.C) : poolU h.geo (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) z =
      homX h.geo r x 0 ∪ homY h.geo r x z 0 := by
    have := pool_union h.geo (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) 0 z
    rw [zero_add] at this
    rw [← this]
    change _ = splitA _ _ _ _ 0 ∪ splitB _ _ _ _ 0 (z-0)
    rw [sub_zero]; rfl
  have cX (s : ℝ) : (homX h.geo r x s).card = d :=
    (paddedRow_card _ _ _ Sum.inl_injective _ _).trans (by
      simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have cY (s : ℝ) : (homY h.geo r x z s).card = d :=
    (paddedRow_card _ _ _ (Sum.inr_injective.comp Sum.inl_injective) _ _).trans (by
      simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have q₀ : Nonempty (c₁.C × c₂.C) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := pairCoin_sum c₁ c₂
    simp at this
  obtain ⟨q₀⟩ := q₀
  have key := split_sum (z := z) (α₂ := c₂.α) c₁.nonneg c₁.sum c₂.sum h₀ hf.range
    (X := homX h.geo r x) (Y := homY h.geo r x z)
    (fun s => splitA_left _ _ _ x s) (fun s => splitB_left _ _ _ x z s)
    (fun s _ t _ hst => (hx q₀).A _ (hf.shift (f (homX h.geo r x t))) hst le_rfl)
    (T := fun q => parentClipCutoff (fun s => c₁.F q (homX h.geo r x s)) (-R) R)
    (fun q => parent_clip_cutoff_mem _ _ _ (by linarith))
    (Q := fun t q => parentClipCutoff
      (fun w => c₂.F q (splitB (mSlot h.geo r.1) r.2 (Sum.inr ∘ Sum.inl) x t w)) (-R) R)
    (fun t q => parent_clip_cutoff_mem _ _ _ (by linarith)) (F₁ := c₁.F) (F₂ := c₂.F)
    (fun q s hs => (hx q₀).readA (c₁.shift q) hs)
    (fun q t ht => (hx q₀).readB (c₂.shift q) t ht)
    (fun s => k₁ _ (cX s)) (fun s => k₂ _ (cY s))
  unfold splitObs
  rw [← key,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [Set.mem_setOf_eq,hU]
  change pairCoin c₁ c₂ q*(if z ≤ parentClipCutoff (fun s => c₁.F q.1 (homX h.geo r x s)) (-R) R+
    parentClipCutoff (fun w => c₂.F q.2 (splitB (mSlot h.geo r.1) r.2 (Sum.inr ∘ Sum.inl) x
      (parentClipCutoff (fun s => c₁.F q.1 (homX h.geo r x s)) (-R) R) w)) (-R) R ∧ _ then (1:ℝ)
        else 0) = _
  unfold pairCoin
  by_cases h₁ : E (homX h.geo r x 0 ∪ homY h.geo r x z 0)
  · simp only [h₁,and_true,ite_true,one_mul]
  · simp only [h₁,and_false,ite_false,zero_mul,mul_zero]

open Classical in
theorem hom_union (h : NodeOK N d 1 1 v τ H) (hk : 3*d+k = N) (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (h₀ : 0 ≤ R) (hR : R ≤ u) (hz : |z| ≤ u) (hL : u ≤ 2*H)
    (hs : 4*(d/lev d 1 1)*τ*u ≤ 1) :
    (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real {x | E (poolU h.geo x z)} =
      ∑ n : Fin (⌊lev d 1 1+lev d 1 1⌋₊+1), resetCountMass (lev d 1 1) n*
        countMean d k (unionObs E) z v (d/lev d 1 1) u n := by
  refine mix_obs h hk c₁ c₂ hR hz (h₀.trans hR) hL hs (unionObs_obs h₀ E)
    (poolU_event h.geo z E) fun r => ae_of_all _ fun x => ?_
  have hU (q : c₁.C × c₂.C) : poolU h.geo (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) z =
      homX h.geo r x 0 ∪ homY h.geo r x z 0 := by
    have := pool_union h.geo (⟨(r,q),x⟩ : mSpace N d 1 1 (c₁.C × c₂.C)) 0 z
    rw [zero_add] at this
    rw [← this]
    change _ = splitA _ _ _ _ 0 ∪ splitB _ _ _ _ 0 (z-0)
    rw [sub_zero]; rfl
  simp only [Set.mem_setOf_eq,hU]
  rw [← sum_mul,pairCoin_sum,one_mul]
  unfold unionObs
  rfl

end
end GainNodes
