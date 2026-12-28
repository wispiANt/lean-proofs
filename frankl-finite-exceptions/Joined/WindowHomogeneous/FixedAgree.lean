module

public import Joined.WindowHomogeneous.FixedReads

@[expose] public section

/-! A read of a group disagrees with the sign of its score with the probability of the child. The
two tests "passes or has nonnegative score" and "passes and has nonnegative score" are both closed
to the right, so the comparison of the cutoffs applies to them. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b n : ℕ} {v : Fin N → ℝ} {τ H z : ℝ} {P₁ P₂ P : Finset (Fin N) → Prop}

def NonnegScore (v : Fin N → ℝ) (S : Finset (Fin N)) : Prop := 0 ≤ ∑ i ∈ S, v i

theorem nonneg_shift (v : Fin N → ℝ) : RightShift v (NonnegScore v) := by
  intro S x y hx hy h hS
  unfold NonnegScore at *
  rw [sum_insert (fun h => hy (mem_of_mem_erase h)),sum_erase_eq_sub hx]
  linarith

/-- Passes or has nonnegative score. -/
def CoinTest.orS (c : CoinTest N v P) : CoinTest N v fun _ => True where
  C := c.C
  fC := c.fC
  α := c.α
  nonneg := c.nonneg
  sum := c.sum
  F q S := c.F q S ∨ NonnegScore v S
  shift q S x y hx hy h := Or.imp (c.shift q S x y hx hy h) (nonneg_shift v S x y hx hy h)
  cert _ _ _ := trivial

/-- Passes and has nonnegative score. -/
def CoinTest.andS (c : CoinTest N v P) : CoinTest N v fun _ => True where
  C := c.C
  fC := c.fC
  α := c.α
  nonneg := c.nonneg
  sum := c.sum
  F q S := c.F q S ∧ NonnegScore v S
  shift q S x y hx hy h := And.imp (c.shift q S x y hx hy h) (nonneg_shift v S x y hx hy h)
  cert _ _ _ := trivial

theorem miss_eq (c : CoinTest N v P) : c.miss d n z = c.orS.pass d n z-c.andS.pass d n z := by
  classical
  unfold CoinTest.miss CoinTest.pass
  change _ = ∑ q : c.C, _-∑ q : c.C, _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  change _ = c.α q*_-c.α q*_
  rw [← mul_sub]
  congr 1
  unfold poolProb
  rw [← pool_sub]
  congr 1; funext S
  by_cases h₁ : c.F q S <;> by_cases h₂ : 0 ≤ ∑ i ∈ S, v i <;>
    simp [h₁,h₂,CoinTest.orS,CoinTest.andS,NonnegScore]

/-- Survival of both cutoffs is the same as passing at that time. -/
theorem cut_pass (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    {s t : ℝ} (hs : s ∈ Set.Ioc (-(a*H)) (a*H)) (ht : t ∈ Set.Ioc (-(b*H)) (b*H)) :
    ∀ᵐ x ∂pairLaw h.geo H c₁ c₂, (s ≤ cutA h.geo H c₁ c₂ x ↔ c₁.F x.1.2.1 (poolA h.geo x s)) ∧
      (t ≤ cutB h.geo H c₁ c₂ s x ↔ c₂.F x.1.2.2 (poolB h.geo x s t)) := by
  have g := h.geo
  haveI := g.neL
  haveI := g.neR
  exact mixture_cutoff_survival (fun r : MRef N d a b × (c₁.C × c₂.C) => r.1.1.val)
    (mWt _ (pairCoin c₁ c₂)) (fun r => mV g v r.1) (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)
    (-(a*H)) (a*H) (-(b*H)) (b*H)
    (fun r y => c₁.F r.2.1 (paddedRow (mSlot g r.1.1) r.1.2 Sum.inl 0 y))
    (fun r y => c₂.F r.2.2 (paddedRow (mSlot g r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1 y))
    (by linarith [h.range_nonneg]) (div_nonneg (Nat.cast_nonneg _) h.lev_pos.le)
    (fun r => h.unmarked r.1)
    (fun r x y hxy => padded_row_shift (mSlot g r.1.1) r.1.2 _ 0 Sum.inl_injective
      (fun j i u hj => (mSlot_kind g r.1.1 i u).1.mp ⟨j,hj.symm⟩) v _ (c₁.shift _) x y hxy)
    (fun r x y hxy => padded_row_shift (mSlot g r.1.1) r.1.2 _ 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (fun j i u hj => (mSlot_kind g r.1.1 i u).2.mp ⟨j,hj.symm⟩) v _ (c₂.shift _) x y hxy)
    s t hs ht

theorem miss_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {A E : Ω → Prop} {w p q e : ℝ} (hY : Measurable Y)
    (h₁ : ∀ᵐ x ∂μ, w ≤ X x ↔ A x ∨ E x) (h₂ : ∀ᵐ x ∂μ, w ≤ Y x ↔ A x ∧ E x)
    (hp : |measuredCutoffTail μ X w-p| ≤ e) (hq : |measuredCutoffTail μ Y w-q| ≤ e) :
    μ.real {x | ¬(A x ↔ E x)} ≤ p-q+2*e := by
  have h₃ : μ.real {x | ¬(A x ↔ E x)} = μ.real ({x | w ≤ X x} \ {x | w ≤ Y x}) := by
    refine measureReal_congr ?_
    filter_upwards [h₁,h₂] with x k₁ k₂
    change ¬(A x ↔ E x) ↔ w ≤ X x ∧ ¬ w ≤ Y x
    rw [k₁,k₂]; tauto
  have hs : ({x | w ≤ Y x} : Set Ω) ≤ᵐ[μ] {x | w ≤ X x} := by
    filter_upwards [h₁,h₂] with x k₁ k₂ k₃
    exact k₁.mpr (Or.inl (k₂.mp k₃).1)
  have h₄ : μ.real ({x | w ≤ X x} \ {x | w ≤ Y x}) =
      measuredCutoffTail μ X w-measuredCutoffTail μ Y w := by
    have h₅ := measureReal_diff_add_inter (μ := μ) (s := {x | w ≤ X x}) (t := {x | w ≤ Y x})
      (hY measurableSet_Ici)
    have h₆ : μ.real ({x | w ≤ X x} ∩ {x | w ≤ Y x}) = μ.real {x | w ≤ Y x} :=
      measureReal_congr (by
        filter_upwards [hs] with x hx
        exact ⟨fun k => k.2,fun k => ⟨hx k,k⟩⟩)
    unfold measuredCutoffTail
    linarith
  rw [h₃,h₄]
  rw [abs_le] at hp hq
  linarith [hp.2,hq.1]

theorem cut_measurable (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    Measurable (cutA h.geo H c₁ c₂) ∧ ∀ s, Measurable (cutB h.geo H c₁ c₂ s) := by
  have ha : (0:ℝ) ≤ a*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
  have hb : (0:ℝ) ≤ b*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
  have k (r : MRef N d a b × (c₁.C × c₂.C)) := actual_clip_pair_measurable
    (fun y => c₁.F r.2.1 (paddedRow (mSlot h.geo r.1.1) r.1.2 Sum.inl 0 y))
    (fun y => c₂.F r.2.2 (paddedRow (mSlot h.geo r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1 y))
    (-(a*H)) (a*H) (-(b*H)) (b*H) (by linarith) (by linarith)
  exact ⟨(measurable_sigma_path_iff _).2 fun r => (k r).1,
    fun s => (measurable_sigma_path_iff _).2 fun r => ((k r).2 (fun _ => s) measurable_const).2⟩

/-- The two groups read the sign of their scores as the children do. -/
theorem read_agree (h : NodeOK N d a b v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    {s t : ℝ} (hs : s ∈ Set.Ioc (-(a*H)) (a*H)) (ht : t ∈ Set.Ioc (-(b*H)) (b*H)) :
    (pairLaw h.geo H c₁ c₂).real {x | ¬(c₁.F x.1.2.1 (poolA h.geo x s) ↔
        NonnegScore v (poolA h.geo x s))} ≤ c₁.miss d a s+2*readErr d a b ∧
      (pairLaw h.geo H c₁ c₂).real {x | ¬(c₂.F x.1.2.2 (poolB h.geo x s t) ↔
        NonnegScore v (poolB h.geo x s t))} ≤ c₂.miss d b t+2*readErr d a b := by
  haveI := pairLaw_prob h c₁ c₂
  rw [miss_eq,miss_eq]
  constructor
  · exact miss_real (pairLaw h.geo H c₁ c₂) (X := cutA h.geo H c₁.orS c₂)
      (Y := cutA h.geo H c₁.andS c₂) (cut_measurable h c₁.andS c₂).1
      ((cut_pass h c₁.orS c₂ hs ht).mono fun _ k => k.1)
      ((cut_pass h c₁.andS c₂ hs ht).mono fun _ k => k.1)
      ((cut_tails h c₁.orS c₂).1 s hs) ((cut_tails h c₁.andS c₂).1 s hs)
  · exact miss_real (pairLaw h.geo H c₁ c₂) (X := cutB h.geo H c₁ c₂.orS s)
      (Y := cutB h.geo H c₁ c₂.andS s) ((cut_measurable h c₁ c₂.andS).2 s)
      ((cut_pass h c₁ c₂.orS hs ht).mono fun _ k => k.2)
      ((cut_pass h c₁ c₂.andS hs ht).mono fun _ k => k.2)
      ((cut_tails h c₁ c₂.orS).2 s ⟨hs.1.le,hs.2⟩ t ht)
      ((cut_tails h c₁ c₂.andS).2 s ⟨hs.1.le,hs.2⟩ t ht)

end
end WindowHomogeneous
