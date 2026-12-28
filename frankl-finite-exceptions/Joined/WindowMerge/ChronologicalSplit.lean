module

public import Joined.WindowMerge.SharedCutoff
public import Joined.WindowMerge.SuccessfulSplit

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
theorem finite_threshold_coin {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ s, 0 ≤ w t) ∧ (∑ t ∈ s, w t) = 1 ∧
      (∀ x, (∑ t ∈ s, if t ≤ f x then w t else 0) = f x) ∧
      (∀ x y, f x ≤ f y → ∀ t ∈ s, t ≤ f x → t ≤ f y) := by
  classical
  have H (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
      ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
        (∀ x ∈ s, (∑ t ∈ s, if t ≤ x then w t else 0) = x) ∧
        ∀ b, 0 ≤ b → (∀ x ∈ s, x ≤ b) → (∑ t ∈ s, w t) ≤ b := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
    | insert a s ha ih =>
      obtain ⟨w,hw,he,hb⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hn : a ∉ s := fun h => (ha a h).false
      let W (t : ℝ) := if t = a then a-∑ u ∈ s, w u else w t
      have hW (t) (ht : t ∈ s) : W t = w t := if_neg (ne_of_mem_of_not_mem ht hn)
      have hsum : (∑ t ∈ insert a s, W t) = a := by
        rw [Finset.sum_insert hn,Finset.sum_congr rfl hW]
        simp [W]
      refine ⟨W,?_,?_,fun b _ h => hsum.trans_le (h a (Finset.mem_insert_self _ _))⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · simp only [W,ite_true]
          exact sub_nonneg.mpr (hb _ (hs _ (Finset.mem_insert_self _ _)) (fun x hx => (ha x hx).le))
        rw [hW t ht]
        exact hw t ht
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · refine Eq.trans (Finset.sum_congr rfl ?_) hsum
        intro t ht
        exact if_pos ((Finset.mem_insert.mp ht).elim le_of_eq fun h => (ha t h).le)
      rw [Finset.sum_insert hn,if_neg (not_le.mpr (ha x hx)),zero_add]
      refine Eq.trans ?_ (he x hx)
      exact Finset.sum_congr rfl fun t ht => by rw [hW t ht]
  let s := insert (1:ℝ) (Finset.univ.image f)
  have hs (x) (hx : x ∈ s) : x ∈ Icc (0:ℝ) 1 := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact hf y
  obtain ⟨w,hw,he,_⟩ := H s (fun x hx => (hs x hx).1)
  refine ⟨s,w,hw,?_,fun x => he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x))),
    fun _ _ h _ _ ht => ht.trans h⟩
  refine Eq.trans (Finset.sum_congr rfl ?_) (he 1 (Finset.mem_insert_self _ _))
  exact fun t ht => (if_pos (hs t ht).2).symm

private theorem fixed_end_B {s u : ℝ} (z : ℝ) (v : Fin 3 → ℝ) (x : StartOneTriple)
    (h : x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0)) (hs : s ≤ u) :
    startOneTripleBStrict s x (z-s) = startOneTripleBStrict u x (z-u) ∨
    v (startOneTripleBStrict s x (z-s)) < v (startOneTripleBStrict u x (z-u)) := by
  have hn : tripleSecond ≠ tripleThird := by decide
  by_cases he : x.2.1 = tripleSecond
  · simp only [startOneTripleBStrict,he,hn,true_and,false_and,ite_false]
    split_ifs with h₁ h₂ h₂
    · exact Or.inl rfl
    · exact (h₂ (h₁.trans_le hs)).elim
    · exact Or.inr (h he)
    · exact Or.inl rfl
  simp [startOneTripleBStrict,he]
theorem chronological_successful_split {n : ℕ} (v : Fin n → Fin 3 → ℝ)
    (A B : (Fin n → Fin 3) → Prop) (κ L R a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hA : ∀ x y : Fin n → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → A x → A y)
    (hB : ∀ x y : Fin n → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → B x → B y) :
    ∀ᵐ x ∂Measure.pi (fun i => startOneTripleMeasure (v i) κ L R),
      let P s := A (fun i => startOneTripleAStrict (x i) s)
      let Q s t := B (fun i => startOneTripleBStrict s (x i) t)
      let X := actualStartCutoff A x a b
      let Y s := parentClipCutoff (Q s) c d
      ∀ z, a+c ≤ z → (z ≤ X+Y X ↔ ∃ s ∈ Set.Icc a b,
        (s = a ∨ P s) ∧ z-s ∈ Set.Icc c d ∧ (z-s = c ∨ Q s (z-s))) := by
  let μ (i) := startOneTripleMeasure (v i) κ L R
  haveI (i : Fin n) : IsProbabilityMeasure (μ i) := start_one_triple_probability _ κ L R hLR hκ (hu i)
  have hg : ∀ᵐ x ∂Measure.pi μ, ∀ i : Fin n,
      ((x i).2.1 = tripleSecond → v i ((x i).1 1) < v i ((x i).1 0)) ∧
      ((x i).2.1 = tripleThird → v i ((x i).1 2) < v i ((x i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (start_strict_gap_ae (v i) κ L R)
  filter_upwards [hg] with x hx
  intro P Q X Y z hz
  have hX : X ∈ Icc a b := parent_clip_cutoff_mem P a b hab
  have hY (s) : Y s ∈ Icc c d := parent_clip_cutoff_mem (Q s) c d hcd
  have h₁ (s) (hs : s ∈ Icc a b) : s ≤ X ↔ s = a ∨ P s := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]; exact iff_of_true hX.1 (Or.inl rfl)
    rw [or_iff_right h.ne']
    exact strict_read_cutoff_iff (fun i => (x i).2.2) P a b s ⟨h,hs.2⟩
      (fun _ _ h => hA _ _ (fun i => strict_A_antitone _ _ (hx i).1 h))
      (fun _ hh => by simp only [P,startOneTripleAStrict,hh])
  have h₂ (s t) (ht : t ∈ Icc c d) : t ≤ Y s ↔ t = c ∨ Q s t := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; exact iff_of_true (hY s).1 (Or.inl rfl)
    rw [or_iff_right h.ne']
    apply strict_read_cutoff_iff (fun i => (x i).2.2-s) (Q s) c d t ⟨h,ht.2⟩
      (fun _ _ h => hB _ _ (fun i => strict_B_antitone _ _ (hx i).2 s h))
    intro u hu
    have he (i : Fin n) : (x i).2.2 < s+u ↔ (x i).2.2 < s+t := by
      simpa only [sub_lt_iff_lt_add',add_comm] using hu i
    simp only [Q,startOneTripleBStrict,he]
  have mono (s u : ℝ) (_ : s ∈ Icc a b) (_ : u ∈ Icc a b) (hs : s ≤ u)
      (ht : z-s ∈ Icc c d) (ht' : z-u ∈ Icc c d) : z-s ≤ Y s → z-u ≤ Y u := by
    rw [h₂ s _ ht,h₂ u _ ht']
    rintro (h|h)
    · exact Or.inl (by linarith only [h,ht'.1,hs])
    exact Or.inr (hB _ _ (fun i => fixed_end_B z _ _ (hx i).1 hs) h)
  rw [successful_clipped_split_iff a b c d X Y z hX (fun s _ => hY s) hz mono]
  constructor
  · rintro ⟨s,hs,h,ht,h'⟩
    exact ⟨s,hs,(h₁ s hs).mp h,ht,(h₂ s _ ht).mp h'⟩
  rintro ⟨s,hs,h,ht,h'⟩
  exact ⟨s,hs,(h₁ s hs).mpr h,ht,(h₂ s _ ht).mpr h'⟩
end
end WindowMerge
