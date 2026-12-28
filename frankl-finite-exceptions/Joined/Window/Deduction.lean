module

public import Joined.Window.Basic
public import Joined.Window.Cases
public import Joined.Window.Diagonal

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem Sequence.maximum_subseq {s : Sequence} (h : s.Maximum) (φ : ℕ → ℕ) :
    (s.subseq φ).Maximum := fun i => h (φ i)

theorem caseS_subseq {s : Sequence} {lam₀ : ℝ} (h : CaseS s lam₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : CaseS (s.subseq φ) lam₀ :=
  ⟨h.1, h.2.comp hφ.tendsto_atTop⟩

/-- The outer deduction of §34. The three branch proofs are the remaining local
steps in this reduction. G1 handles the star alternative and G4 provides the
diffuse hypothesis for the delta alternative. -/
theorem reduce_W_to_cases (hG1 : Stmt_G1) (hG4 : Stmt_G4)
    (hCaseC : ∀ s : Sequence, s.Base → s.Maximum → CaseC s → s.EventuallyBlock)
    (hCaseE : ∀ s : Sequence, s.Base → s.Maximum → CaseE s → s.EventuallyBlock)
    (hDiffuse : ∀ s : Sequence, s.Base → s.Maximum →
      LocationCase s → s.Diffuse → s.EventuallyBlock) :
    Stmt_W := by
  apply finite_window_iff.mpr
  apply maximal_reduction
  intro s hs hm
  by_contra hbad
  have hf : ∃ᶠ i in atTop, ¬ IsBlock (s.params i) (s.family i) := by
    simpa [Filter.Frequently, Sequence.EventuallyBlock] using hbad
  obtain ⟨φ, hφ, hFail⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, hψ, hCases⟩ := cases (s.subseq φ) (Sequence.base_subseq hs hφ)
  let a := s.subseq (φ ∘ ψ)
  have ha : a.Base := Sequence.base_subseq hs (hφ.comp hψ)
  have haM : a.Maximum := Sequence.maximum_subseq hm _
  have haFail (i : ℕ) : ¬ IsBlock (a.params i) (a.family i) := hFail (ψ i)
  have contradict (he : a.EventuallyBlock) : False := by
    obtain ⟨i, hi⟩ := he.exists
    exact haFail i hi
  rcases hCases with ⟨lam₀, hS⟩ | hC | hE | hΔ
  · obtain ⟨ξ, hξ, hAlt⟩ := hG1 a lam₀ ha hS id strictMono_id
    rcases hAlt with ⟨he, _⟩ | ⟨hDiff, hlog⟩
    · obtain ⟨i, hi⟩ := he.exists
      have hv := (ha.1 (ξ i)).1.2.2
      exact haFail (ξ i) ⟨0, by simpa [width] using (Nat.le_add_right _ _).trans hv, hi⟩
    · let b := a.subseq ξ
      have hLoc : LocationCase b := Or.inl ⟨lam₀, caseS_subseq hS hξ, hlog⟩
      have hb := Sequence.base_subseq ha hξ
      have hbM := Sequence.maximum_subseq haM ξ
      obtain ⟨i, hi⟩ := (hDiffuse b hb hbM hLoc hDiff).exists
      exact haFail (ξ i) hi
  · exact contradict (hCaseC a ha haM hC)
  · exact contradict (hCaseE a ha haM hE)
  · exact contradict (hDiffuse a ha haM (Or.inr hΔ) (hG4 a ha hΔ.1 hΔ.2.1))

end Window
