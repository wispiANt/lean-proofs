module

public import Joined.Recover.DeviationFinish
public import Joined.Recover.Theorem81

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

theorem recovery_base_subseq (s : Sequence) {φ : ℕ → ℕ} (hs : s.Base)
    (hφ : StrictMono φ) : (s.subseq φ).Base := by
  exact ⟨fun i => hs.1 (φ i), hs.2.1.comp hφ.tendsto_atTop, hs.2.2.comp hφ.tendsto_atTop⟩

theorem recovery_caseS_subseq (s : Sequence) {φ : ℕ → ℕ} {lam₀ : ℝ}
    (hs : CaseS s lam₀) (hφ : StrictMono φ) : CaseS (s.subseq φ) lam₀ :=
  ⟨hs.1,hs.2.comp hφ.tendsto_atTop⟩

/-- The two alternatives for the size of the test variance in §7. -/
theorem bounded_width_variance_cases (P : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (Tendsto (P ∘ ψ) atTop atTop ∨ ∃ M : ℝ, ∀ i, P (ψ i) ≤ M) := by
  by_cases h : ∃ M : ℝ, ∃ᶠ i in atTop, P i ≤ M
  · obtain ⟨M,hM⟩ := h
    obtain ⟨ψ,hψ,hbound⟩ := extraction_of_frequently_atTop hM
    exact ⟨ψ,hψ,Or.inr ⟨M,hbound⟩⟩
  · refine ⟨id,strictMono_id,Or.inl (tendsto_atTop.mpr fun M => ?_)⟩
    have hM : ¬ (∃ᶠ i in atTop, P i ≤ M) := fun hb => h ⟨M,hb⟩
    exact (not_frequently.mp hM).mono fun i hi => (lt_of_not_ge hi).le

/-- The last step of the bounded-variance branch applies the exact
star theorem after controlling only the extra rows on the slice. -/
theorem bounded_width_exact_star (s : Sequence) {lam₀ : ℝ} (hs : s.Base)
    (hCase : CaseS s lam₀)
    (hExtra : Tendsto (fun i => (((s.family i) \ block (s.params i) 0).card : ℝ) /
      (block (s.params i) 0).card) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, s.family i = block (s.params i) 0 := by
  apply star_recovery s lam₀ hs hCase
  refine squeeze_zero (fun i => ?_) (fun i => ?_) hExtra
  · unfold density
    positivity
  · let a := s.params i
    let D := s.family i
    let C := block a 0
    have hC : width a 0 ≤ a.n := by
      simpa [width] using (Nat.le_add_right a.t a.d).trans (hs.1 i).1.2.2
    have hDom : C.card ≤ D.card := (hs.1 i).2.2.2.2.2.2 _ hC
    have hD := card_sdiff_add_card_inter D C
    have hC' := card_sdiff_add_card_inter C D
    rw [inter_comm C D] at hC'
    have hMiss : (C \ D).card ≤ (D \ C).card := by omega
    change density C (· ∉ D) ≤ _
    unfold density
    have he : C.filter (· ∉ D) = C \ D := by
      ext x
      simp
    rw [he]
    change ((C \ D).card : ℝ)/C.card ≤ ((D \ C).card : ℝ)/C.card
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hMiss) (Nat.cast_nonneg _)

end Window.Recover
