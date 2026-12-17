module

public import Badea.Realize
public import Badea.Placement

@[expose] public section

/-! The truncation adapts Anthropic, PBC (2026), Minimal/Blocks.lean, Apache-2.0. -/
open IspMinimal Polynomial Module
namespace Badea
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

theorem canonical_tails (g : Geometry K) (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) :
    ∃ M : ℝ, 0 < M ∧ ∀ A ∈ Alg2 t, ‖realize g A‖ ≤ 1 →
    ∃ c : ℕ → ℂ, (∀ i ∈ Finset.range q, ‖c i‖ ≤ M) ∧
    (∑ i ∈ Finset.range q, c i • t ^ i) * t ^ 2 = A := by
  have ht0 := ht.pow_eq_zero
  have hf := ht.finrank_eq
  obtain ⟨x,hx,_⟩ := ht
  have hi : LinearIndependent ℂ (fun a : Fin q => (t ^ (a : ℕ)) x) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (span_pow_of_cyclic ht0 hx).ge
      (by simp [hf])
  let ev : (Fin q → ℂ) →ₗ[ℝ] (K →L[ℂ] K) := {
    toFun := fun c => ∑ i, c i • t ^ (i : ℕ)
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro a c
      simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_assoc] }
  let probe := fun B : g.embed.range →L[ℝ] g.embed.range => (chart g).symm (B (chart g x))
  have horb (c : Fin q → ℂ) :
      probe (realize g (ev c)) = ∑ i, c i • (t ^ (i : ℕ)) x := by
    change (chart g).symm (represented g (ev c) (chart g x)) = _
    rw [represented_apply, LinearEquiv.symm_apply_apply]
    change (∑ i, c i • t ^ (i : ℕ)) x = _
    rw [_root_.sum_apply]
    rfl
  obtain ⟨M,hM,h⟩ := canonical_coefficient_bound _ hi
    ((realize g).toLinearMap.comp ev) probe horb
  refine ⟨M,hM,?_⟩
  rintro A ⟨f,rfl⟩ hA
  let p := X ^ 2 * f
  have htr : aeval t p = ∑ a ∈ Finset.range q, p.coeff a • t ^ a := by
    rw [aeval_eq_sum_range' (show p.natDegree < p.natDegree + 1 + q by omega) t]
    symm
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
    · intro a _ ha
      rw [Finset.mem_range, not_lt] at ha
      rw [pow_eq_zero_of_le ha ht0, smul_zero]
  have he : ev (fun i => p.coeff i) = aeval t p := by
    rw [htr, Finset.sum_range (fun a => p.coeff a • t ^ a)]
    rfl
  have hn : ‖realize g (ev (fun i => p.coeff i))‖ ≤ 1 := by rw [he]; exact hA
  refine ⟨fun i => if i+2 < q then f.coeff i else 0, ?_, ?_⟩
  · intro i _
    dsimp only
    split
    next hlt =>
      have hb := h (fun i => p.coeff i) hn ⟨i+2,hlt⟩
      simpa [p, coeff_X_pow_mul] using hb
    next => simpa using hM.le
  · rw [mul_comm (X^2 : ℂ[X]) f, map_mul, map_pow, aeval_X]
    have hf' : aeval t f = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • t ^ a :=
      aeval_eq_sum_range' (by omega) t
    rw [hf', Finset.sum_mul, Finset.sum_mul]
    have hz (i : ℕ) (hi : q ≤ i+2) : (f.coeff i • t ^ i) * t ^ 2 = 0 := by
      rw [smul_mul_assoc, ← pow_add, pow_eq_zero_of_le hi ht0, smul_zero]
    trans ∑ i ∈ Finset.range q, (f.coeff i • t ^ i) * t ^ 2
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only
      split
      · rfl
      · rw [hz i (by omega), zero_smul, zero_mul]
    · apply Finset.sum_subset
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        exact hz i (by omega)

end Badea
