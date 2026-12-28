module

public import Joined.PoissonMaximum
public import Joined.PriceAssembled
public import Joined.Recover.BoundedWidthStar
public import Joined.Recover.SectionChecked
public import Joined.Recover.SectionTransferBridge

@[expose] public section

open Filter Diffuse
open scoped Topology

namespace Window.Recover

/-- Theorem G1 from the price and Poisson theorems and the section results
at a common coupling constant. -/
theorem diffuse_bounded_at (hPrice : PriceTheorem) (hMax : PoissonMaximum)
    {C : ℝ} (hC : 0 < C) (hSection : SectionLemmaAt C) (hTransfer : SectionTransferAt C) : Window.Stmt_G1 := by
  intro s lam₀ hs hCase φ hφ
  let t := s.subseq φ
  have ht := recovery_base_subseq s hs hφ
  have hCase' := recovery_caseS_subseq s hCase hφ
  obtain ⟨σ,P,hσ,hScale,_,hB,hPois,hCorrection,hFit,hTail,hTranslation,hCoupling,hMass⟩ :=
    bounded_width_pricing t ht hCase' hC hSection hPrice
  obtain ⟨f,hf,hVar | ⟨M,hM⟩⟩ := bounded_width_variance_cases P.scale
  · exact ⟨f,hf,Or.inr (bounded_width_diffuse_on t ht hCase' P hScale hB hPois
      hCorrection hTail (hσ.symm ▸ hTransfer) hf hVar)⟩
  · have hModel := bounded_width_model_density t P hB hPois hTail hMass
    obtain ⟨g,κ₀,hg,hPhase,hκ₀,hT⟩ := bounded_width_phase_on t ht hCase' P
      hB hCorrection hMax hModel hf hM
    have hStar := bounded_width_star_on t ht hCase' P hB hPois hCorrection hFit hTail
      hTranslation hCoupling (hf.comp hg) (fun i => hM (g i)) κ₀ hκ₀ hT
    exact ⟨f ∘ g,hf.comp hg,Or.inl ⟨hStar,hPhase⟩⟩

theorem diffuse_bounded_of_inputs (hPrice : PriceTheorem) (hMax : PoissonMaximum)
    (hSection : SectionLemma) (hTransfer : SectionTransfer) : Window.Stmt_G1 := by
  obtain ⟨C,hC,hSection⟩ := hSection
  exact diffuse_bounded_at hPrice hMax hC hSection (fun s hs σ _ => hTransfer s hs σ)

theorem diffuse_bounded_with_inputs (hPrice : PriceTheorem) (hMax : PoissonMaximum)
    (hSection : SectionLemma) (hTransfer : SectionTransfer) :
    ∀ (s : Sequence) (lam₀ : ℝ), s.Base → CaseS s lam₀ →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (((∀ᶠ i in atTop, s.family (φ (ψ i)) = block (s.params (φ (ψ i))) 0) ∧
          lam₀ ≤ Real.log ((2 : ℕ) : ℝ)) ∨
         ((s.subseq (φ ∘ ψ)).Diffuse ∧ Real.log ((2 : ℕ) : ℝ) ≤ lam₀)) := by
  simpa only [Window.Stmt_G1,Nat.cast_ofNat] using diffuse_bounded_of_inputs hPrice hMax hSection hTransfer

/-- G1 in the original shared statement, using all four checked section inputs. -/
theorem diffuse_bounded : Window.Stmt_G1 :=
  diffuse_bounded_at Diffuse.price Diffuse.poisson_maximum
    sectionCoverageConstant_pos section_lemma_checked section_transfer_checked

/-- Expanded statement for the self-contained challenge export. -/
theorem diffuse_bounded_expanded :
    ∀ (s : Sequence) (lam₀ : ℝ), s.Base → CaseS s lam₀ →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (((∀ᶠ i in atTop, s.family (φ (ψ i)) = block (s.params (φ (ψ i))) 0) ∧
          lam₀ ≤ Real.log ((2 : ℕ) : ℝ)) ∨
         ((s.subseq (φ ∘ ψ)).Diffuse ∧ Real.log ((2 : ℕ) : ℝ) ≤ lam₀)) := by
  simpa only [Window.Stmt_G1,Nat.cast_ofNat] using diffuse_bounded

end Window.Recover
