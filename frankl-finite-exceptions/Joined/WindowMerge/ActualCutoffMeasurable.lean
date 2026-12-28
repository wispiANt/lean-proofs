module

public import Joined.WindowMerge.ActualMergeDifference
public import Joined.WindowMerge.StartScoreMonotonicity

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem measurable_left_step_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → ℝ → Prop) (b u : ℝ) (hbu : b ≤ u)
    (hP : ∀ ω s z, s < z → P ω z → ∃ q : ℚ, s < (q:ℝ) ∧ (q:ℝ) ≤ z ∧ P ω q) (hm : ∀ z, MeasurableSet {ω | P ω z}) :
    Measurable (fun ω => parentClipCutoff (P ω) b u) := by
  apply measurable_of_Ioi
  intro s
  by_cases hb : s < b
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s = univ := by
      ext ω
      exact iff_true_intro (hb.trans_le (parent_clip_cutoff_mem (P ω) b u hbu).1)
    rw [he]
    exact MeasurableSet.univ
  by_cases hs : s ≤ u
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s =
        ⋃ q : {r : ℚ // s < (r:ℝ) ∧ (r:ℝ) ≤ u}, {ω | P ω q.val} := by
        ext ω
        rw [mem_iUnion]
        change s < parentClipCutoff (P ω) b u ↔ _
        rw [strict_clip_cutoff_pass (P ω) b u s ⟨le_of_not_gt hb,hs⟩]
        constructor
        · rintro ⟨z,hz,hsz,hpz⟩
          obtain ⟨q,hsq,hqz,hq⟩ := hP ω s z hsz hpz
          exact ⟨⟨q,hsq,hqz.trans hz.2⟩,hq⟩
        · rintro ⟨q,hq⟩
          exact ⟨q.val,⟨(le_of_not_gt hb).trans q.2.1.le,q.2.2⟩,q.2.1,hq⟩
    rw [he]
    exact MeasurableSet.iUnion fun q => hm q.val
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s = ∅ := by
      ext ω
      exact iff_false_intro (fun h => hs ((show s < parentClipCutoff (P ω) b u from h).le.trans
        (parent_clip_cutoff_mem (P ω) b u hbu).2))
    rw [he]
    exact MeasurableSet.empty

private theorem rational_left_read {n : ℕ} (time : Fin n → ℝ) {s z : ℝ} (hs : s < z) :
    ∃ q : ℚ, s < (q:ℝ) ∧ (q:ℝ) ≤ z ∧ ∀ i, time i < (q:ℝ) ↔ time i < z := by
  classical
  let S := insert s ((Finset.univ.image time).filter (fun x => x < z))
  have h : s ∈ S := Finset.mem_insert_self _ _
  have hne : S.Nonempty := ⟨_,h⟩
  have hz : S.max' hne < z := by
    rcases Finset.mem_insert.mp (S.max'_mem hne) with he|he
    · exact he.trans_lt hs
    · exact (Finset.mem_filter.mp he).2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hz
  refine ⟨q,(Finset.le_max' S _ h).trans_lt hq,hq'.le,fun i =>
    ⟨fun hi => hi.trans hq',fun hi => lt_of_le_of_lt (Finset.le_max' S _ ?_) hq⟩⟩
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_A_read_measurable (x : Ω → StartOneTriple) (s : Ω → ℝ)
    (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun y => startOneTripleAStrict (x y) (s y)) ∧
    Measurable (fun y => startOneTripleA (x y) (s y)) := by
  have he (i : Fin 3) : Measurable (fun y => (x y).1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp hx.fst
  have ha := measurableSet_eq_fun hx.snd.fst (measurable_const (a := tripleSecond))
  exact ⟨(he 1).ite (ha.inter (measurableSet_lt hx.snd.snd hs)) (he 0),
    (he 1).ite (ha.inter (measurableSet_le hx.snd.snd hs)) (he 0)⟩

theorem actual_B_read_measurable (x : Ω → StartOneTriple) (s t : Ω → ℝ)
    (hx : Measurable x) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun y => startOneTripleBStrict (s y) (x y) (t y)) := by
  have he (i : Fin 3) : Measurable (fun y => (x y).1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp hx.fst
  exact (he 0).ite ((measurableSet_eq_fun hx.snd.fst measurable_const).inter
    (measurableSet_lt hx.snd.snd hs))
    ((he 2).ite ((measurableSet_eq_fun hx.snd.fst measurable_const).inter
      (measurableSet_lt hx.snd.snd (hs.add ht))) (he 1))

theorem actual_B_pass_measurable {n : ℕ} (B : (Fin n → Fin 3) → Prop)
    (x : Ω → Fin n → StartOneTriple) (s t : Ω → ℝ)
    (hx : Measurable x) (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {y | B (fun i => startOneTripleBStrict (s y) (x y i) (t y))} := by
  have hm : Measurable (fun y i => startOneTripleBStrict (s y) (x y i) (t y)) :=
    Measurable.of_eval fun i => actual_B_read_measurable _ _ _ ((measurable_pi_apply i).comp hx) hs ht
  exact hm (Set.toFinite {u | B u}).measurableSet

theorem actual_clip_pair_measurable {n : ℕ} (A B : (Fin n → Fin 3) → Prop)
    (a₀ a₁ b₀ b₁ : ℝ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    let Ω := Fin n → StartOneTriple
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    Measurable X ∧ ∀ S : Ω → ℝ, Measurable S →
      MeasurableSet {q : Ω × ℝ | P q.1 (S q.1) q.2} ∧
      Measurable (fun x => parentClipCutoff (P x (S x)) b₀ b₁) := by
  intro Ω X P
  constructor
  · apply measurable_left_step_cutoff _ a₀ a₁ ha
    · intro x s z hs hz
      obtain ⟨q,hq,hq',he⟩ := rational_left_read (fun i => (x i).2.2) hs
      refine ⟨q,hq,hq',?_⟩
      simpa only [startOneTripleAStrict,he] using hz
    · intro z
      have hm : Measurable (fun x : Ω => fun i => startOneTripleAStrict (x i) z) :=
        Measurable.of_eval fun i => (start_A_strict_measurable z).comp (measurable_pi_apply i)
      exact hm (Set.toFinite {u | A u}).measurableSet
  intro S hS
  refine ⟨actual_B_pass_measurable B _ _ _ measurable_fst (hS.comp measurable_fst) measurable_snd,?_⟩
  apply measurable_left_step_cutoff _ b₀ b₁ hb
  · intro x s z hs hz
    obtain ⟨q,hq,hq',he⟩ := rational_left_read (fun i => (x i).2.2-S x) hs
    have he' (i : Fin n) : (x i).2.2 < S x+q ↔ (x i).2.2 < S x+z := by
      simpa only [sub_lt_iff_lt_add',add_comm] using he i
    refine ⟨q,hq,hq',?_⟩
    simpa only [P,startOneTripleBStrict,he'] using hz
  · intro t
    exact actual_B_pass_measurable B _ _ _ measurable_id hS measurable_const
end
end WindowMerge
