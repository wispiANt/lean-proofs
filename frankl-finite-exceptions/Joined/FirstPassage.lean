module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

open Classical in
/-- Paths on which the first crossing has not occurred before time t. -/
noncomputable def survivingPaths {Ω : Type*} (sample : Finset Ω)
    (cross : ℕ → Ω → Prop) (t : ℕ) : Finset Ω :=
  sample.filter fun ω => ∀ k < t, ¬ cross k ω

open Classical in
/-- Finite supermartingale first-passage bound. The step hypothesis is
required only on the paths which survive the current test. -/
theorem first_passage_card_bound {Ω : Type*} (sample : Finset Ω)
    (cross : ℕ → Ω → Prop) (potential : ℕ → Ω → ℝ) (L : ℕ) (level : ℝ)
    (hpos : ∀ t ω, 0 ≤ potential t ω)
    (hhit : ∀ t ≤ L, ∀ ω ∈ sample, cross t ω → level ≤ potential t ω)
    (hstep : ∀ t ≤ L,
      (∑ ω ∈ survivingPaths sample cross (t + 1), potential (t + 1) ω) ≤
        ∑ ω ∈ survivingPaths sample cross (t + 1), potential t ω) :
    ((sample.filter (fun ω => ∃ t ≤ L, cross t ω)).card : ℝ) * level ≤
      ∑ ω ∈ sample, potential 0 ω := by
  classical
  let S := survivingPaths sample cross
  have hzero : S 0 = sample := by
    ext ω
    simp [S, survivingPaths]
  have hsucc (t : ℕ) : S (t + 1) = (S t).filter (fun ω => ¬ cross t ω) := by
    ext ω
    simp only [S, survivingPaths, mem_filter]
    constructor
    · rintro ⟨hω, h⟩
      exact ⟨⟨hω, fun k hk => h k (by omega)⟩, h t (by omega)⟩
    · rintro ⟨⟨hω, h⟩, ht⟩
      refine ⟨hω, fun k hk => ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkt | hkt
      · simpa [hkt] using ht
      · exact h k hkt
  have hb (t : ℕ) (ht : t ≤ L + 1) :
      (((sample \ S t).card : ℝ) * level + ∑ ω ∈ S t, potential t ω) ≤
        ∑ ω ∈ sample, potential 0 ω := by
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      have hs : S t ⊆ sample := filter_subset _ _
      have hdiff : sample \ S (t + 1) = (sample \ S t) ∪ (S t).filter (cross t) := by
        rw [hsucc]
        ext ω
        simp only [mem_sdiff, mem_filter, mem_union, not_and_or, not_not]
        constructor
        · rintro ⟨hω, hn | hc⟩
          · exact Or.inl ⟨hω, hn⟩
          · by_cases hw : ω ∈ S t
            · exact Or.inr ⟨hw, hc⟩
            · exact Or.inl ⟨hω, hw⟩
        · rintro (⟨hω, hw⟩ | ⟨hw, hc⟩)
          · exact ⟨hω, Or.inl hw⟩
          · exact ⟨hs hw, Or.inr hc⟩
      have hd : Disjoint (sample \ S t) ((S t).filter (cross t)) := by
        apply disjoint_left.mpr
        intro ω hω hz
        exact (mem_sdiff.mp hω).2 (mem_filter.mp hz).1
      have hcost : (((S t).filter (cross t)).card : ℝ) * level ≤
          ∑ ω ∈ (S t).filter (cross t), potential t ω := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun ω hω =>
          hhit t (by omega) ω (hs (mem_filter.mp hω).1) (mem_filter.mp hω).2
      have hsplit : (∑ ω ∈ (S t).filter (cross t), potential t ω) +
          (∑ ω ∈ S (t + 1), potential t ω) = ∑ ω ∈ S t, potential t ω := by
        rw [hsucc, sum_filter_add_sum_filter_not]
      have h' := hstep t (by omega)
      change (∑ ω ∈ S (t + 1), potential (t + 1) ω) ≤ ∑ ω ∈ S (t + 1), potential t ω at h'
      have hh := ih (by omega)
      rw [hdiff, card_union_of_disjoint hd, Nat.cast_add, add_mul]
      linarith only [hcost, hsplit, h', hh]
  have he : sample.filter (fun ω => ∃ t ≤ L, cross t ω) = sample \ S (L + 1) := by
    ext ω
    simp only [mem_filter, mem_sdiff, S, survivingPaths, not_and_or, not_forall, not_not]
    constructor
    · rintro ⟨hω, t, ht, hc⟩
      exact ⟨hω, Or.inr ⟨t, by omega, hc⟩⟩
    · rintro ⟨hω, hn | ⟨t, ht, hc⟩⟩
      · exact (hn hω).elim
      · exact ⟨hω, t, by omega, hc⟩
  rw [he]
  exact (le_add_of_nonneg_right (sum_nonneg fun ω _ => hpos _ ω)).trans (hb _ le_rfl)

end WindowRanks
