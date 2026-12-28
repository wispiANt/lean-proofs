module

public import Joined.GainNodes.PairSide
public import Joined.WindowHomogeneous.PlainNode
public import Joined.WindowMerge.StartScoreMonotonicity

@[expose] public section

/-! The cutoffs of the merge experiment on a smaller window. -/

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H R z : ℝ} {C : Type}

theorem splitA_congr {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) {x : Fin (n+1) → StartOneTriple}
    {s t : ℝ} (h : ∀ i, (x i).2.2 < s ↔ (x i).2.2 < t) :
    splitA slot e row x s = splitA slot e row x t := by
  unfold splitA startOneTripleAStrict; simp only [h]

theorem splitB_congr {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) {x : Fin (n+1) → StartOneTriple}
    {s s' t t' : ℝ} (h : ∀ i, (x i).2.2 < s ↔ (x i).2.2 < s')
    (h' : ∀ i, (x i).2.2 < s+t ↔ (x i).2.2 < s'+t') :
    splitB slot e row x s t = splitB slot e row x s' t' := by
  unfold splitB startOneTripleBStrict; simp only [h,h']

/-- The rows move in the direction of the labels. -/
structure Reg (g : Geo N d a b) (v : Fin N → ℝ) (x : mSpace N d a b C) : Prop where
  A : ∀ Q, RightShift v Q → Antitone fun s => Q (poolA g x s)
  B : ∀ Q, RightShift v Q → ∀ s, Antitone fun t => Q (poolB g x s t)
  S : ∀ Q, RightShift v Q → ∀ z, Monotone fun s => Q (poolB g x s (z-s))

theorem strict_B_start (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hx : x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0)) (z : ℝ) {s t : ℝ} (h : s ≤ t) :
    startOneTripleBStrict s x (z-s) = startOneTripleBStrict t x (z-t) ∨
      v (startOneTripleBStrict s x (z-s)) < v (startOneTripleBStrict t x (z-t)) := by
  have e₁ : s+(z-s) = z := by ring
  have e₂ : t+(z-t) = z := by ring
  by_cases hs : x.2.1 = tripleSecond ∧ x.2.2 < s
  · have ht : x.2.1 = tripleSecond ∧ x.2.2 < t := ⟨hs.1,hs.2.trans_le h⟩
    left; simp only [startOneTripleBStrict,ite_eq_left hs,ite_eq_left ht]
  by_cases ht : x.2.1 = tripleSecond ∧ x.2.2 < t
  · right
    have h₃ : ¬(x.2.1 = tripleThird ∧ x.2.2 < s+(z-s)) := fun h => by
      have := ht.1.symm.trans h.1; exact absurd this (by decide)
    simp only [startOneTripleBStrict,ite_eq_right hs,ite_eq_left ht,ite_eq_right h₃]
    exact hx ht.1
  · left; simp only [startOneTripleBStrict,ite_eq_right hs,ite_eq_right ht,e₁,e₂]

theorem rows_mono {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (hr₁ : Function.Injective row₁) (hr₂ : Function.Injective row₂)
    (h₁ : ∀ j i u, row₁ j = slot (i,u) → u = 0) (h₂ : ∀ j i u, row₂ j = slot (i,u) → u = 1)
    (v : Λ → ℝ) {x : Fin (n+1) → StartOneTriple}
    (hx : ∀ i, ((x i).2.1 = tripleSecond →
        paddedScores slot e v i ((x i).1 1) < paddedScores slot e v i ((x i).1 0)) ∧
      ((x i).2.1 = tripleThird →
        paddedScores slot e v i ((x i).1 2) < paddedScores slot e v i ((x i).1 1)))
    (Q : Finset Λ → Prop) (hQ : ∀ S x y, x ∈ S → y ∉ S → v x < v y → Q S → Q (insert y (S.erase x))) :
    (Antitone fun s => Q (splitA slot e row₁ x s)) ∧
      (∀ s, Antitone fun t => Q (splitB slot e row₂ x s t)) ∧
        ∀ z, Monotone fun s => Q (splitB slot e row₂ x s (z-s)) :=
  ⟨fun _ _ hst => padded_row_shift slot e row₁ 0 hr₁ h₁ v Q hQ _ _ fun i =>
      strict_A_antitone _ _ (hx i).1 hst,
    fun s _ _ ht => padded_row_shift slot e row₂ 1 hr₂ h₂ v Q hQ _ _ fun i =>
      strict_B_antitone _ _ (hx i).2 s ht,
    fun z _ _ hst => padded_row_shift slot e row₂ 1 hr₂ h₂ v Q hQ _ _ fun i =>
      strict_B_start _ _ (hx i).1 z hst⟩

theorem reg_path (h : NodeOK N d a b v τ H) (r : MRef N d a b × C) :
    ∀ᵐ x ∂mPath h.geo v H r.1, Reg (C := C) h.geo v ⟨r,x⟩ := by
  have hp := h.range_nonneg
  haveI hi (i) : IsProbabilityMeasure (startOneTripleMeasure (mV h.geo v r.1 i) (d/lev d a b)
      (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :=
    start_one_triple_probability _ _ _ _ (by linarith)
      (div_nonneg (Nat.cast_nonneg _) h.lev_pos.le) (h.unmarked r.1 i)
  have hg : ∀ᵐ x ∂mPath h.geo v H r.1, ∀ i,
      ((x i).2.1 = tripleSecond → mV h.geo v r.1 i ((x i).1 1) < mV h.geo v r.1 i ((x i).1 0)) ∧
      ((x i).2.1 = tripleThird → mV h.geo v r.1 i ((x i).1 2) < mV h.geo v r.1 i ((x i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval (fun i => startOneTripleMeasure (mV h.geo v r.1 i)
      (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) i).quasiMeasurePreserving.ae
      (start_strict_gap_ae (mV h.geo v r.1 i) _ _ _)
  filter_upwards [hg] with x hx
  have k := rows_mono (mSlot h.geo r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) Sum.inl_injective
    (Sum.inr_injective.comp Sum.inl_injective)
    (fun j i u hj => (mSlot_kind h.geo _ i u).1.mp ⟨j,hj.symm⟩)
    (fun j i u hj => (mSlot_kind h.geo _ i u).2.mp ⟨j,hj.symm⟩) v hx
  exact ⟨fun Q hQ => (k Q hQ).1,fun Q hQ => (k Q hQ).2.1,fun Q hQ => (k Q hQ).2.2⟩

theorem reg_ae (h : NodeOK N d a b v τ H) [Fintype C] {α : C → ℝ} :
    ∀ᵐ x ∂mLaw h.geo v H C α, Reg h.geo v x := mixture_support _ _ _ fun r => reg_path h r

variable {g : Geo N d a b} {x : mSpace N d a b C} {Q : Finset (Fin N) → Prop} {lo hi w : ℝ}

theorem Reg.readA (hx : Reg g v x) (hQ : RightShift v Q) (hw : w ∈ Set.Ioc lo hi) :
    w ≤ parentClipCutoff (fun s => Q (poolA g x s)) lo hi ↔ Q (poolA g x w) :=
  strict_read_cutoff_iff (fun i => (x.2 i).2.2) (fun s => Q (poolA g x s)) lo hi w hw (hx.A Q hQ)
    fun u hu => by
      change Q (splitA _ _ _ _ _) ↔ Q (splitA _ _ _ _ _)
      rw [splitA_congr (mSlot g x.1.1.1) x.1.1.2 _ hu]

theorem Reg.readB (hx : Reg g v x) (hQ : RightShift v Q) (s : ℝ) (hw : w ∈ Set.Ioc lo hi) :
    w ≤ parentClipCutoff (fun t => Q (poolB g x s t)) lo hi ↔ Q (poolB g x s w) :=
  strict_read_cutoff_iff (fun i => (x.2 i).2.2-s) (fun t => Q (poolB g x s t)) lo hi w hw
    (hx.B Q hQ s) fun u hu => by
      change Q (splitB _ _ _ _ _ _) ↔ Q (splitB _ _ _ _ _ _)
      rw [splitB_congr (mSlot g x.1.1.1) x.1.1.2 _ (fun _ => Iff.rfl) (t := u) (t' := w) fun i => by
        have := hu i; constructor <;> intro h
        · linarith [this.mp (by linarith)]
        · linarith [this.mpr (by linarith)]]

/-- The sum of the cutoffs on the window `[-R,R]`. -/
def sumOn (g : Geo N d a b) (R : ℝ) (F₁ F₂ : Finset (Fin N) → Prop) (x : mSpace N d a b C) : ℝ :=
  let T := parentClipCutoff (fun s => F₁ (poolA g x s)) (-R) R
  T+parentClipCutoff (fun t => F₂ (poolB g x T t)) (-R) R

theorem clip_same {P : ℝ → Prop} (hR : 0 ≤ R) (hH : R ≤ H)
    (h₁ : -R ≤ parentClipCutoff P (-H) H) (h₂ : parentClipCutoff P (-H) H ≤ R) :
    parentClipCutoff P (-R) R = parentClipCutoff P (-H) H := by
  have hb (K : ℝ) (hK : 0 ≤ K) : BddAbove ({-K} ∪ {z | z ∈ Set.Icc (-K) K ∧ P z}) :=
    ⟨K,by rintro y (hy|hy)
          · rw [Set.mem_singleton_iff.mp hy]; linarith
          · exact hy.1.2⟩
  apply le_antisymm
  · refine csSup_le ⟨-R,Or.inl rfl⟩ ?_
    rintro y (hy|hy)
    · rw [Set.mem_singleton_iff.mp hy]; exact h₁
    · exact le_csSup (hb H (hR.trans hH)) (Or.inr ⟨⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩,hy.2⟩)
  · have hm := parent_clip_cutoff_mem P (-R) R (by linarith)
    refine csSup_le ⟨-H,Or.inl rfl⟩ ?_
    rintro y (hy|hy)
    · rw [Set.mem_singleton_iff.mp hy]; linarith [hm.1]
    · have hy' : y ≤ R := (le_csSup (hb H (hR.trans hH)) (Or.inr hy)).trans h₂
      by_cases hy₁ : -R ≤ y
      · exact le_csSup (hb R hR) (Or.inr ⟨⟨hy₁,hy'⟩,hy.2⟩)
      · linarith [hm.1]

/-- Off the events that a row leaves the window `[-R,R]`, both windows give the same split. -/
theorem Reg.window (hx : Reg g v x) {F₁ F₂ : Finset (Fin N) → Prop} (h₂ : RightShift v F₂)
    (hR : 0 ≤ R) (hH : R < H) (hz : |z| ≤ 2*R)
    (k₁ : -R ≤ parentClipCutoff (fun s => F₁ (poolA g x s)) (-H) H)
    (k₂ : parentClipCutoff (fun s => F₁ (poolA g x s)) (-H) H < R)
    (k₃ : z+R ≤ R → -R ≤ parentClipCutoff (fun t => F₂ (poolB g x (z+R) t)) (-H) H)
    (k₄ : -R ≤ z-R → parentClipCutoff (fun t => F₂ (poolB g x (z-R) t)) (-H) H < R) :
    z ≤ sumOn g H F₁ F₂ x ↔ z ≤ sumOn g R F₁ F₂ x := by
  unfold sumOn
  dsimp only
  rw [clip_same hR hH.le k₁ k₂.le]
  set T := parentClipCutoff (fun s => F₁ (poolA g x s)) (-H) H
  have hz' := abs_le.mp hz
  have mR := parent_clip_cutoff_mem (fun t => F₂ (poolB g x T t)) (-R) R (by linarith)
  have mH := parent_clip_cutoff_mem (fun t => F₂ (poolB g x T t)) (-H) H (by linarith)
  by_cases c₁ : z-T ≤ -R
  · refine iff_of_true ?_ (by linarith [mR.1])
    by_cases c₂ : z-T ≤ -H
    · linarith [mH.1]
    · have q₁ := (hx.readB h₂ (z+R) (w := -R) (lo := -H) (hi := H) ⟨by linarith,by linarith⟩).mp
        (k₃ (by linarith))
      have q₂ := hx.S F₂ h₂ z (show z+R ≤ T by linarith) (by
        change F₂ (poolB g x (z+R) (z-(z+R)))
        rwa [show z-(z+R) = -R by ring])
      have := (hx.readB h₂ T (w := z-T) (lo := -H) (hi := H)
        ⟨by linarith,by linarith⟩).mpr q₂
      linarith
  · by_cases c₂ : z-T ≤ R
    · have q₁ := hx.readB h₂ T (w := z-T) (lo := -H) (hi := H) ⟨by linarith,by linarith⟩
      have q₂ := hx.readB h₂ T (w := z-T) (lo := -R) (hi := R) ⟨by linarith,by linarith⟩
      have q₃ := q₁.trans q₂.symm
      constructor <;> intro h
      · linarith [q₃.mp (by linarith)]
      · linarith [q₃.mpr (by linarith)]
    · refine iff_of_false (fun h => ?_) (by linarith [mR.2])
      have q₁ := (hx.readB h₂ T (w := z-T) (lo := -H) (hi := H)
        ⟨by linarith,by linarith [mH.2]⟩).mp (by linarith)
      have q₂ := hx.S F₂ h₂ z (show T ≤ z-R by linarith) q₁
      change F₂ (poolB g x (z-R) (z-(z-R))) at q₂
      rw [show z-(z-R) = R by ring] at q₂
      exact absurd ((hx.readB h₂ (z-R) (w := R) (lo := -H) (hi := H)
        ⟨by linarith,hH.le⟩).mpr q₂) (not_le.mpr (k₄ (by linarith)))

end
end GainNodes
