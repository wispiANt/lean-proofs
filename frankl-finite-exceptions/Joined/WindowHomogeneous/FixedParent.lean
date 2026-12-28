module

public import Joined.WindowHomogeneous.FixedReads
public import Joined.WindowHomogeneous.FixedScores
public import Joined.WindowHomogeneous.ParentTail

@[expose] public section

/-! The parent pool in the merge experiment: the union at any start, versions that are monotone on
every path, and the law of a right closed event. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem union_start {n : ℕ} {U V W Λ : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype Λ] [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W)) (e : U ⊕ (V ⊕ W) ≃ Λ)
    (h₁ : ∀ j i u, Sum.inl j = slot (i,u) → u = 0)
    (h₂ : ∀ j i u, (Sum.inr ∘ Sum.inl) j = slot (i,u) → u = 1)
    (h₃ : ∀ j i u, (Sum.inr ∘ Sum.inr) j = slot (i,u) → u = 2)
    (x : Fin (n+1) → StartOneTriple) (s t : ℝ) :
    splitA slot e Sum.inl x s ∪ splitB slot e (Sum.inr ∘ Sum.inl) x s t =
      splitU slot e Sum.inl (Sum.inr ∘ Sum.inl) x (s+t) := by
  rw [splitU_eq_compl slot e h₁ h₂ h₃]
  let σ (i : Fin n) := strictReadOrientation s t (x i.succ)
  have hl (y : StartOneTriple) :
      strictReadOrientation s t y 2 = strictReadOrientation 0 (s+t) y 2 := by
    unfold strictReadOrientation
    have k₀ : (Equiv.swap tripleFirst tripleSecond) 2 = 2 := by decide
    have hn : tripleSecond ≠ tripleThird := by decide
    simp only [zero_add]
    by_cases h₄ : y.2.1 = tripleSecond
    · simp only [h₄,hn,false_and,if_false,true_and]
      split_ifs <;> simp [Equiv.trans_apply,k₀]
    · simp only [h₄,false_and,if_false]
  unfold splitO splitA splitB
  rw [padded_row_read slot e _ 0 h₁ σ _ (fun _ => strict_read_orientation_left s t _),
    padded_row_read slot e _ 1 h₂ σ _ (fun _ => strict_read_orientation_right s t _),
    padded_row_read slot e _ 2 h₃ σ _ (fun _ => hl _)]
  set f := (permuteMarkedPositions slot σ).trans e
  ext y
  obtain ⟨p,rfl⟩ := f.surjective y
  simp only [Finset.mem_union,Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_apply,f.injective.eq_iff]
  rcases p with p | p | p <;> simp

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ}

/-- The pool of the parent at time `z`. -/
def poolU (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (z : ℝ) : Finset (Fin N) :=
  splitU (mSlot g x.1.1.1) x.1.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x.2 z

theorem mSlot_third (g : Geo N d a b) (n : Fin (⌊lev d a b+lev d a b⌋₊+1)) (j) (i : Fin n.val)
    (u : Fin 3) (h : (Sum.inr ∘ Sum.inr) j = mSlot g n (i,u)) : u = 2 := by
  have h₁ := (mSlot_kind g n i u).1
  have h₂ := (mSlot_kind g n i u).2
  by_cases k₁ : u = 0
  · obtain ⟨x,hx⟩ := h₁.mpr k₁; rw [hx] at h; cases h
  by_cases k₂ : u = 1
  · obtain ⟨x,hx⟩ := h₂.mpr k₂; rw [hx] at h; cases h
  omega

theorem pool_union (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (s t : ℝ) :
    poolA g x s ∪ poolB g x s t = poolU g x (s+t) :=
  union_start (mSlot g x.1.1.1) x.1.1.2
    (fun j i u hj => (mSlot_kind g _ i u).1.mp ⟨j,hj.symm⟩)
    (fun j i u hj => (mSlot_kind g _ i u).2.mp ⟨j,hj.symm⟩) (mSlot_third g _) x.2 s t

theorem pool_disjoint (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (s t : ℝ) :
    Disjoint (poolA g x s) (poolB g x s t) :=
  split_disjoint (mSlot g x.1.1.1) x.1.1.2 Sum.inl (Sum.inr ∘ Sum.inl)
    (fun j i u hj => (mSlot_kind g _ i u).1.mp ⟨j,hj.symm⟩)
    (fun j i u hj => (mSlot_kind g _ i u).2.mp ⟨j,hj.symm⟩) (fun i j h => by cases h) x.2 s t

theorem pool_sum (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (s t : ℝ) :
    ∑ i ∈ poolU g x (s+t), v i = ∑ i ∈ poolA g x s, v i+∑ i ∈ poolB g x s t, v i := by
  rw [← pool_union,sum_union (pool_disjoint g x s t)]

/-- Every right closed test is monotone along the path of the parent, and its cutoff reads it. -/
def Regular (g : Geo N d a b) (v : Fin N → ℝ) {C : Type} (x : mSpace N d a b C) : Prop :=
  ∀ Q : Finset (Fin N) → Prop, RightShift v Q → Antitone fun z => Q (poolU g x z)

theorem regular_ae (h : NodeOK N d a b v τ H) {C : Type} [Fintype C] {α : C → ℝ} :
    ∀ᵐ x ∂mLaw h.geo v H C α, Regular h.geo v x := by
  refine mixture_support _ _ _ fun r => ?_
  have hp := h.range_nonneg
  haveI hi (i) : IsProbabilityMeasure (startOneTripleMeasure (mV h.geo v r.1 i) (d/lev d a b)
      (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :=
    start_one_triple_probability _ _ _ _ (by linarith)
      (div_nonneg (Nat.cast_nonneg _) h.lev_pos.le) (h.unmarked r.1 i)
  have hg : ∀ᵐ x ∂mPath h.geo v H r.1, ∀ i, ((x i).2.1 = tripleThird →
      mV h.geo v r.1 i ((x i).1 2) < mV h.geo v r.1 i ((x i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => ((measurePreserving_eval (fun i => startOneTripleMeasure (mV h.geo v r.1 i)
      (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) i).quasiMeasurePreserving.ae
      (start_strict_gap_ae (mV h.geo v r.1 i) _ _ _)).mono fun _ h => h.2
  filter_upwards [hg] with x hx Q hQ
  exact splitU_antitone (mSlot h.geo r.1.1) r.1.2
    (fun j i u hj => (mSlot_kind h.geo _ i u).1.mp ⟨j,hj.symm⟩)
    (fun j i u hj => (mSlot_kind h.geo _ i u).2.mp ⟨j,hj.symm⟩) (mSlot_third h.geo _) v Q hQ hx

theorem Regular.cut {g : Geo N d a b} {C : Type} {x : mSpace N d a b C} (hx : Regular g v x)
    {Q : Finset (Fin N) → Prop} (hQ : RightShift v Q) {lo hi z : ℝ} (hz : z ∈ Set.Ioc lo hi) :
    z ≤ parentClipCutoff (fun t => Q (poolU g x t)) lo hi ↔ Q (poolU g x z) :=
  strict_read_cutoff_iff (fun i => (x.2 i).2.2) (fun t => Q (poolU g x t)) lo hi z hz (hx Q hQ)
    (fun u hu => by unfold poolU; rw [splitU_congr (mSlot g x.1.1.1) x.1.1.2 _ _ hu])

end
end WindowHomogeneous
