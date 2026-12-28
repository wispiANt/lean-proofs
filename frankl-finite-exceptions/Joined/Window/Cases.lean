module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Sequences
public import Joined.Window.Parameters

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem Sequence.base_subseq {s : Sequence} (hs : s.Base) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (s.subseq φ).Base :=
  ⟨fun i => hs.1 (φ i), hs.2.1.comp hφ.tendsto_atTop, hs.2.2.comp hφ.tendsto_atTop⟩

private theorem subseq_diverges_or_bounded (f : ℕ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop) ∨
      ∃ C : ℝ, ∀ᶠ i in atTop, f i ≤ C := by
  by_cases h : ∃ C : ℝ, ∀ᶠ i in atTop, f i ≤ C
  · exact Or.inr h
  · left
    apply subseq_tendsto_of_neBot
    rw [inf_map_atTop_neBot_iff]
    intro U hU N
    obtain ⟨C, hC⟩ := mem_atTop_sets.mp hU
    have hf : ∃ᶠ i in atTop, C < f i := by
      simpa only [Filter.Frequently, not_lt] using (fun hC => h ⟨C, hC⟩)
    obtain ⟨i, hi, hci⟩ := frequently_atTop.mp hf N
    exact ⟨i, hi, hC _ hci.le⟩

theorem tends_zero_or_lower (f : ℕ → ℝ) (hf : ∀ᶠ i in atTop, 0 ≤ f i) :
    Tendsto f atTop (𝓝 0) ∨ ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ε ≤ f i := by
  by_cases h : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ε ≤ f i
  · exact Or.inr h
  · left
    refine tendsto_order.mpr ⟨fun b hb => hf.mono fun _ hi => hb.trans_le hi, fun b hb => ?_⟩
    by_contra hbad
    exact h ⟨b, hb, by simpa only [Filter.Frequently, not_le] using hbad⟩

private theorem smallZ_cases (s : Sequence)
    (hs : s.Base) (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0))
    (hLog : BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam)) :
    CaseDelta s ∨ ∃ φ : ℕ → ℕ, StrictMono φ ∧ CaseE (s.subseq φ) := by
  by_cases h : LittleO (fun i => Real.log (s.params i).lam) (fun i => Real.log (s.params i).W)
  · exact Or.inl ⟨hLam, hZ, h⟩
  · right
    unfold LittleO at h
    push Not at h
    obtain ⟨ε, he, hfreq⟩ := h
    have hp : ∀ᶠ i in atTop, 1 < (s.params i).lam ∧ 1 < (s.params i).W :=
      (hLam.eventually_gt_atTop 1).and ((Sequence.width_tendsto hs).eventually_gt_atTop 1)
    have hposfreq : ∃ᶠ i in atTop,
        ε * |Real.log (s.params i).W| < |Real.log (s.params i).lam| ∧
        1 < (s.params i).lam ∧ 1 < (s.params i).W := hfreq.and_eventually hp
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hposfreq
    refine ⟨φ, hφ, hLam.comp hφ.tendsto_atTop, ?_, Or.inr ⟨ε, he, ?_⟩⟩
    · obtain ⟨C, hC, hb⟩ := hLog
      exact ⟨C, hC, hφ.tendsto_atTop.eventually hb⟩
    · refine Eventually.of_forall fun i => ?_
      obtain ⟨hii, hLami, hWi⟩ := hφb i
      rw [abs_of_pos (Real.log_pos hLami), abs_of_pos (Real.log_pos hWi)] at hii
      change (s.params (φ i)).W ^ ε ≤ (s.params (φ i)).lam
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hWi), mul_comm, ← Real.exp_log (zero_lt_one.trans hLami)]
      exact Real.exp_le_exp.mpr hii.le

theorem cases (s : Sequence) (hs : s.Base) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ lam₀ : ℝ, CaseS (s.subseq φ) lam₀) ∨ CaseC (s.subseq φ) ∨
        CaseE (s.subseq φ) ∨ CaseDelta (s.subseq φ)) := by
  rcases subseq_diverges_or_bounded (fun i => (s.params i).lam) with hdiv | ⟨B, hB⟩
  · obtain ⟨φ, hφ, hLam⟩ := hdiv
    let s₁ := s.subseq φ
    change Tendsto (fun i => (s₁.params i).lam) atTop atTop at hLam
    obtain hratio | ⟨C, hC⟩ := subseq_diverges_or_bounded
      (fun i => (s₁.params i).Zsq / Real.log (s₁.params i).lam)
    · obtain ⟨ψ, hψ, hψD⟩ := hratio
      exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inr (Or.inl ⟨hLam.comp hψ.tendsto_atTop, hψD⟩)⟩
    · have hs₁ := Sequence.base_subseq hs hφ
      have hLog : BigO (fun i => (s₁.params i).Zsq) (fun i => Real.log (s₁.params i).lam) := by
        refine ⟨max 1 C, by positivity, ?_⟩
        filter_upwards [hC, hLam.eventually_gt_atTop 1] with i hCi hLami
        have hp := Real.log_pos hLami
        rw [abs_of_nonneg (Sequence.Zsq_nonneg hs₁ i), abs_of_pos hp]
        exact (div_le_iff₀ hp).mp (hCi.trans (le_max_right _ _))
      have hZN : ∀ᶠ i in atTop, 0 ≤ (s₁.params i).Z :=
        Eventually.of_forall fun _ => Real.sqrt_nonneg _
      rcases tends_zero_or_lower (fun i => (s₁.params i).Z) hZN with hZ | ⟨c, hc, hf⟩
      · rcases smallZ_cases s₁ hs₁ hLam hZ hLog with hΔ | ⟨ψ, hψ, hE⟩
        · exact ⟨φ, hφ, Or.inr (Or.inr (Or.inr hΔ))⟩
        · exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inr (Or.inr (Or.inl hE))⟩
      · obtain ⟨ψ, hψ, hb⟩ := extraction_of_frequently_atTop hf
        obtain ⟨M, hM, hLogM⟩ := hLog
        exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inr (Or.inr (Or.inl
          ⟨hLam.comp hψ.tendsto_atTop, ⟨M, hM, hψ.tendsto_atTop.eventually hLogM⟩,
            Or.inl ⟨c, hc, Eventually.of_forall hb⟩⟩))⟩
  · have hLamI : ∀ᶠ i in atTop, (s.params i).lam ∈ Set.Icc (1 / 100 : ℝ) B :=
      hB.mono fun i hi => ⟨Sequence.lambda_lower hs i, hi⟩
    obtain ⟨l, hl, φ, hφ, ht⟩ := isCompact_Icc.isSeqCompact.subseq_of_frequently_in hLamI.frequently
    exact ⟨φ, hφ, Or.inl ⟨l, hl.1, ht⟩⟩

end Window
