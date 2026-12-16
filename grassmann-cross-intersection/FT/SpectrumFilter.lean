module

public import FT.SpectrumDefs

@[expose] public section

/-! A self-adjoint operator triangular in the containment filtration is scalar
on each orthogonal layer. This also applies when some layers vanish. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a j : ℕ}

lemma centered_orthogonal {f : Gr K V a → ℝ} (hf : avg f = 0) :
    ∀ g ∈ layer K V a 0, ip f g = 0 := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨S,hS,rfl⟩ := he
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hS), inc_bot, ip_one_right, hf]
  | zero => simp [ip, avg]
  | add _ _ _ _ h₁ h₂ => rw [ip_add_right, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [ip_smul_right, h, mul_zero]

omit [Fintype K] [FiniteDimensional K V] in
lemma layer_triangular (T : (Gr K V a → ℝ) →ₗ[ℝ] (Gr K V a → ℝ)) (c : ℝ)
    (h₀ : ∀ f ∈ layer K V a j, T f ∈ layer K V a j)
    (tri : ∀ S : Submodule K V, finrank K S = j+1 →
      T (inc a S) - c • inc a S ∈ layer K V a j)
    (f : Gr K V a → ℝ) (hf : f ∈ layer K V a (j+1)) :
    T f - c • f ∈ layer K V a j := by
  induction hf using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨S,hS,rfl⟩ := he
    rcases eq_or_lt_of_le hS with h|h
    · exact tri S h
    · have hs := inc_mem_layer a (Nat.lt_succ_iff.mp h)
      exact Submodule.sub_mem _ (h₀ _ hs) (Submodule.smul_mem _ _ hs)
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ h₁ h₂
  | smul t _ _ h =>
    rw [map_smul, smul_comm c t, ← smul_sub]
    exact Submodule.smul_mem _ _ h

lemma layer_bound (L : ℝ) (T : (Gr K V a → ℝ) →ₗ[ℝ] (Gr K V a → ℝ))
    (hT : ∀ f g, ip (T f) g = ip f (T g))
    (h₀ : ∀ j ≤ a, ∀ f ∈ layer K V a j, T f ∈ layer K V a j)
    (cut : ℕ) (tri : ∀ j < a, cut ≤ j → ∃ c : ℝ, c ≤ L ∧
      ∀ S : Submodule K V, finrank K S = j+1 → T (inc a S) - c • inc a S ∈ layer K V a j)
    (f : Gr K V a → ℝ) (hf : ∀ g ∈ layer K V a cut, ip f g = 0) :
    ip f (T f) ≤ L * ip f f := by
  suffices ∀ j ≤ a, ∀ u ∈ layer K V a j, (∀ g ∈ layer K V a cut, ip u g = 0) →
      ip u (T u) ≤ L * ip u u from this a le_rfl f (layer_full _) hf
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu hu'
    by_cases h : j ≤ cut
    · have he := (ip_self_eq_zero _).mp (hu' u (layer_mono h hu))
      simp [he, ip, avg]
    cases j with
    | zero => omega
    | succ i =>
      obtain ⟨c,hc,htri⟩ := tri i hj (by omega)
      obtain ⟨p,r,rfl,hp,hr⟩ := ip_split u (layer K V a i)
      have hp' : ∀ g ∈ layer K V a cut, ip p g = 0 := by
        intro g hg
        have t := hu' g hg
        rwa [ip_add_left, hr _ (layer_mono (show cut ≤ i by omega) hg), add_zero] at t
      have hbd := ih i (by omega) (by omega) p hp hp'
      have hrmem : r ∈ layer K V a (i+1) := by
        have t := Submodule.sub_mem _ hu (layer_mono (Nat.le_succ i) hp)
        rwa [add_sub_cancel_left] at t
      have hrel := hr _ (layer_triangular T c (h₀ i (by omega)) htri r hrmem)
      rw [ip_sub_right, ip_smul_right, sub_eq_zero] at hrel
      have h₁ := hr p hp
      have h₂ := hr _ (h₀ i (by omega) p hp)
      have h₃ : ip p (T r) = 0 := by rw [← hT, ip_comm, h₂]
      rw [map_add]
      simp only [ip_add_left, ip_add_right, hrel, h₁, h₂, h₃, ip_comm p r]
      linarith [mul_le_mul_of_nonneg_right hc (ip_self_nonneg r)]

end FT
