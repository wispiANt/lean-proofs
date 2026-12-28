module

public import Joined.Mean.RowLikelihood

@[expose] public section

/-! A design permutation followed by a uniform order of its free labels is one design
permutation. The free order therefore disappears from every average, and the weight of
the marks is unchanged. -/

open Finset Window WindowTree LastTools
open scoped BigOperators Pointwise

namespace WindowMean

variable {a m n : ℕ}

/-- An order of the free positions, extended by the identity on the designated positions. -/
theorem exists_free_extension (D : Row m) (e : Fin a ↪ Fin m) (he : univ.map e = Dᶜ)
    (p : Equiv.Perm (Fin a)) : ∃ g : Equiv.Perm (Fin m), (∀ x ∈ D, g x = x) ∧
      ∀ i, g (e i) = e (p i) := by
  classical
  have hmem (i) : e i ∈ Dᶜ := he ▸ mem_map_of_mem e (mem_univ i)
  refine ⟨p.extendDomain (Equiv.ofInjective e e.injective),?_,fun i => ?_⟩
  · intro x hx
    apply Equiv.Perm.extendDomain_apply_not_subtype
    rintro ⟨i,rfl⟩
    exact mem_compl.mp (hmem i) hx
  · have := Equiv.Perm.extendDomain_apply_image p (Equiv.ofInjective e e.injective) i
    simpa using this

/-- Two embeddings with the same image differ by an order of the source. -/
theorem exists_source_perm (e f : Fin a ↪ Fin n) (h : univ.map e = univ.map f) :
    ∃ g : Equiv.Perm (Fin a), ∀ i, e i = f (g i) := by
  have hx (i) : ∃ j, f j = e i := by
    have : e i ∈ univ.map f := h ▸ mem_map_of_mem e (mem_univ i)
    obtain ⟨j,-,hj⟩ := mem_map.mp this
    exact ⟨j,hj⟩
  choose g hg using hx
  have hinj : Function.Injective g := fun i j hij => e.injective (by rw [← hg i,← hg j,hij])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj),fun i => (hg i).symm⟩

theorem absorb_order (φ : Fin m ↪ Fin n) (D M : Row m) (hM : M ⊆ D) (w : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (hσ : ∀ π, univ.map (σ π) = (π • Dᶜ).map φ)
    (e : Fin a ↪ Fin m) (he : univ.map e = Dᶜ)
    (G : (Fin a ↪ Fin n) → (↥D → Fin m) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), (∏ x ∈ π • M, w x) *
      𝔼 p : Equiv.Perm (Fin a), G (p.toEmbedding.trans (σ π)) fun x => π x) =
    𝔼 π : Equiv.Perm (Fin m), (∏ x ∈ π • M, w x) *
      G (e.trans (π.toEmbedding.trans φ)) fun x => π x := by
  have himage (π : Equiv.Perm (Fin m)) :
      univ.map (σ π) = univ.map (e.trans (π.toEmbedding.trans φ)) := by
    rw [hσ,← map_map,← map_map,he]
    congr 1
    ext x
    simp only [mem_map,mem_smul_finset,Equiv.coe_toEmbedding]
    rfl
  have h₁ (π : Equiv.Perm (Fin m)) :
      (𝔼 p : Equiv.Perm (Fin a), G (p.toEmbedding.trans (σ π)) fun x => π x) =
        𝔼 p : Equiv.Perm (Fin a),
          G (p.toEmbedding.trans (e.trans (π.toEmbedding.trans φ))) fun x => π x := by
    obtain ⟨g,hg⟩ := exists_source_perm _ _ (himage π)
    refine Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun p => ?_
    refine congrArg (fun u => G u fun x => π x) (Function.Embedding.ext fun i => ?_)
    exact hg (p i)
  simp_rw [h₁,mul_expect]
  rw [expect_comm]
  refine Eq.trans (expect_congr rfl fun p _ => ?_) (expect_const (univ_nonempty
    (α := Equiv.Perm (Fin a))) _)
  obtain ⟨g,hg,hge⟩ := exists_free_extension D e he p
  refine Fintype.expect_equiv (Equiv.mulRight g) _ _ fun π => ?_
  have hgM : g • M = M := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_smul_finset])
    obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy
    change g x ∈ M
    rwa [hg x (hM hx)]
  simp only [Equiv.coe_mulRight]
  rw [mul_smul,hgM]
  congr 2
  · refine Function.Embedding.ext fun i => ?_
    change φ (π (e (p i))) = φ (π (g (e i)))
    rw [hge]
  · funext x
    change π x = π (g x)
    rw [hg x x.2]

end WindowMean
