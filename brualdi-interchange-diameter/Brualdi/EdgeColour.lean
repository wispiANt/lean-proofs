module

public import Mathlib

@[expose] public section

namespace BipartiteFeedback

open Finset

private theorem regular_fiber_count {E A : Type} [DecidableEq A]
    (s : Finset E) (a : E → A) (t : ℕ)
    (ha : ∀ i, (s.filter fun e => a e = i).card = t) (I : Finset A) :
    I.card * t = (s.filter fun e => a e ∈ I).card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (sum_const_nat fun i _ => ha i).symm

/-- Count the edges out of a subset of the left vertices to check Hall's
condition, then choose an actual edge for every matched pair of vertices. -/
private theorem regular_matching {E L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (s : Finset E) (a : E → L) (b : E → R)
    (t : ℕ) (ht : 0 < t)
    (hl : ∀ i, (s.filter fun e => a e = i).card = t)
    (hr : ∀ j, (s.filter fun e => b e = j).card = t) :
    ∃ m : Finset E, m ⊆ s ∧ (∀ i, ∃! e, e ∈ m ∧ a e = i) ∧
      (∀ j, ∃! e, e ∈ m ∧ b e = j) := by
  classical
  have hcard : Fintype.card L = Fintype.card R := by
    apply Nat.eq_of_mul_eq_mul_right ht
    calc
      Fintype.card L * t = s.card := by simpa using regular_fiber_count s a t hl univ
      _ = Fintype.card R * t := by simpa using (regular_fiber_count s b t hr univ).symm
  let N (i : L) := (s.filter fun e => a e = i).image b
  have hall : ∀ I : Finset L, I.card ≤ (I.biUnion N).card := by
    intro I
    refine Nat.le_of_mul_le_mul_right ?_ ht
    rw [regular_fiber_count s a t hl I, regular_fiber_count s b t hr (I.biUnion N)]
    apply card_le_card
    intro e he
    obtain ⟨hes, hei⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hes, mem_biUnion.mpr
      ⟨a e, hei, mem_image.mpr ⟨e, mem_filter.mpr ⟨hes, rfl⟩, rfl⟩⟩⟩
  obtain ⟨g, hginj, hg⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hgsurj := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩).2
  have hedge : ∀ i, ∃ e, e ∈ s ∧ a e = i ∧ b e = g i := by
    intro i
    obtain ⟨e, he, hbe⟩ := mem_image.mp (hg i)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hbe⟩
  choose w hw using hedge
  refine ⟨univ.image w, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact (hw i).1
  · intro i
    refine ⟨w i, ⟨mem_image_of_mem w (mem_univ i), (hw i).2.1⟩, ?_⟩
    rintro e ⟨he, hae⟩
    obtain ⟨i', _, rfl⟩ := mem_image.mp he
    exact congrArg w ((hw i').2.1.symm.trans hae)
  · intro j
    obtain ⟨i, rfl⟩ := hgsurj j
    refine ⟨w i, ⟨mem_image_of_mem w (mem_univ i), (hw i).2.2⟩, ?_⟩
    rintro e ⟨he, hbe⟩
    obtain ⟨i', _, rfl⟩ := mem_image.mp he
    exact congrArg w (hginj ((hw i').2.2.symm.trans hbe))

private theorem degree_after_matching {E A : Type} [DecidableEq E] [DecidableEq A]
    (s m : Finset E) (a : E → A) (t : ℕ) (hms : m ⊆ s)
    (hs : ∀ i, (s.filter fun e => a e = i).card = t + 1)
    (hm : ∀ i, ∃! e, e ∈ m ∧ a e = i) (i : A) :
    ((s \ m).filter fun e => a e = i).card = t := by
  have heq : (s \ m).filter (fun e => a e = i) =
      (s.filter fun e => a e = i) \ (m.filter fun e => a e = i) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  have hsub : (m.filter fun e => a e = i) ⊆ (s.filter fun e => a e = i) :=
    filter_subset_filter _ hms
  have hone : (m.filter fun e => a e = i).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa only [mem_filter] using hm i
  rw [heq, card_sdiff_of_subset hsub, hs, hone, Nat.add_sub_cancel]

private theorem colour_matching_step {E A : Type} [DecidableEq E]
    (s m : Finset E) (a : E → A) (t : ℕ) (hms : m ⊆ s)
    (hm : ∀ i, ∃! e, e ∈ m ∧ a e = i)
    (f : E → ℕ) (hf : ∀ e ∈ s \ m, f e < t)
    (hc : ∀ i u, u < t → ∃! e, e ∈ s \ m ∧ a e = i ∧ f e = u)
    (i : A) (u : ℕ) (hu : u < t + 1) :
    ∃! e, e ∈ s ∧ a e = i ∧ (if e ∈ m then t else f e) = u := by
  by_cases hut : u = t
  · subst u
    obtain ⟨e, ⟨hem, hae⟩, he⟩ := hm i
    refine ⟨e, ⟨hms hem, hae, ite_eq_left hem⟩, ?_⟩
    rintro d ⟨hds, had, hd⟩
    by_cases hdm : d ∈ m
    · exact he d ⟨hdm, had⟩
    · rw [ite_eq_right hdm] at hd
      exact ((hf d (mem_sdiff.mpr ⟨hds, hdm⟩)).ne hd).elim
  · obtain ⟨e, ⟨hem, hae, hfe⟩, he⟩ := hc i u (by omega)
    obtain ⟨hes, hen⟩ := mem_sdiff.mp hem
    refine ⟨e, ⟨hes, hae, (ite_eq_right hen).trans hfe⟩, ?_⟩
    rintro d ⟨hds, had, hd⟩
    by_cases hdm : d ∈ m
    · rw [ite_eq_left hdm] at hd
      exact (hut hd.symm).elim
    · rw [ite_eq_right hdm] at hd
      exact he d ⟨mem_sdiff.mpr ⟨hds, hdm⟩, had, hd⟩

private theorem regular_colour_on {E L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (a : E → L) (b : E → R) (t : ℕ)
    (s : Finset E)
    (hl : ∀ i, (s.filter fun e => a e = i).card = t)
    (hr : ∀ j, (s.filter fun e => b e = j).card = t) :
    ∃ f : E → ℕ, (∀ e ∈ s, f e < t) ∧
      (∀ i u, u < t → ∃! e, e ∈ s ∧ a e = i ∧ f e = u) ∧
      (∀ j u, u < t → ∃! e, e ∈ s ∧ b e = j ∧ f e = u) := by
  classical
  induction t generalizing s with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro e he
      have h : 0 < (s.filter fun d => a d = a e).card :=
        card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      rw [hl] at h
      exact h
    · intro i u hu
      exact (Nat.not_lt_zero u hu).elim
    · intro j u hu
      exact (Nat.not_lt_zero u hu).elim
  | succ t ih =>
    obtain ⟨m, hms, hma, hmb⟩ := regular_matching s a b (t+1) (Nat.succ_pos _) hl hr
    obtain ⟨f, hf, hfa, hfb⟩ := ih (s \ m)
      (degree_after_matching s m a t hms hl hma)
      (degree_after_matching s m b t hms hr hmb)
    refine ⟨fun e => if e ∈ m then t else f e, ?_,
      colour_matching_step s m a t hms hma f hf hfa,
      colour_matching_step s m b t hms hmb f hf hfb⟩
    intro e he
    change (if e ∈ m then t else f e) < t + 1
    by_cases hem : e ∈ m
    · rw [ite_eq_left hem]
      exact Nat.lt_succ_self t
    · rw [ite_eq_right hem]
      exact Nat.lt_succ_of_lt (hf e (mem_sdiff.mpr ⟨he, hem⟩))

/-- Every finite regular bipartite multigraph splits into perfect matchings.
The edge type records individual copies, including parallel edges. -/
theorem regular_edge_colouring {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (a : E → L) (b : E → R) (t : ℕ)
    (hl : ∀ i, (Finset.univ.filter fun e => a e = i).card = t)
    (hr : ∀ j, (Finset.univ.filter fun e => b e = j).card = t) :
    ∃ f : E → Fin t, (∀ i u, ∃! e, a e = i ∧ f e = u) ∧
      (∀ j u, ∃! e, b e = j ∧ f e = u) := by
  obtain ⟨f, hf, hfa, hfb⟩ := regular_colour_on a b t univ hl hr
  refine ⟨fun e => ⟨f e, hf e (mem_univ e)⟩, ?_, ?_⟩
  · intro i u
    simpa only [mem_univ, true_and, Fin.ext_iff] using hfa i u.val u.isLt
  · intro j u
    simpa only [mem_univ, true_and, Fin.ext_iff] using hfb j u.val u.isLt

end BipartiteFeedback
