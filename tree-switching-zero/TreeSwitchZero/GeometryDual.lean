module

public import TreeSwitchZero.GeometryNumerator

@[expose] public section


/-!
# The coordinate functionals for the critical substitution

For an independent list I shorter than the dimension, genericity
puts q outside its span. Extend the coordinate functionals to the
polynomial space, correcting their values at q by a fixed functional
annihilating the list. This realizes the duals in Wu–Yang (8)–(9).
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset Submodule Module
noncomputable section
variable {ι K V F : Type} [Field K] [DecidableEq ι]
variable {s I : Finset ι} {a : ι → MvPolynomial V K} {q : MvPolynomial V K}

omit [DecidableEq ι] in
lemma Generic.outside (hq : Generic (Lin V K) s a q) (hs : I ⊆ s)
    (hc : I.card < finrank K (Lin V K)) :
    q ∉ span K (a '' (I : Set ι)) := by
  intro h
  have hfin := I.finite_toSet.image a
  have := Module.Finite.span_of_finite K hfin
  exact hc.not_ge ((finrank_mono (hq.2 _ hs h)).trans ((finrank_span_le_ncard _ hfin).trans
    ((Set.ncard_image_le I.finite_toSet).trans (by rw [Set.ncard_coe_finset]))))

lemma dual_exists (hq : Generic (Lin V K) s a q) (hs : I ⊆ s)
    (hc : I.card < finrank K (Lin V K)) (hi : LinearIndepOn K a (I : Set ι)) :
    ∃ φ : ι → MvPolynomial V K →ₗ[K] K,
      (∀ i ∈ I, φ i q = 0) ∧
      (∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0) := by
  let U := span K (a '' (I : Set ι))
  obtain ⟨g, hg, hgq⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) (hq.outside hs hc) 1
  have hz : ∀ j ∈ I, g (a j) = 0 := fun j hj =>
    LinearMap.congr_fun hg ⟨a j, subset_span ⟨j, hj, rfl⟩⟩
  have ex : ∀ i, ∃ f : MvPolynomial V K →ₗ[K] K, i ∈ I →
      f q = 0 ∧ ∀ j ∈ I, f (a j) = if j = i then 1 else 0 := by
    intro i
    by_cases h : i ∈ I
    · let W := span K (a '' ((I : Set ι) \ {i}))
      obtain ⟨f, hf, hfi⟩ := LinearMap.exists_extend_of_notMem
        (0 : W →ₗ[K] K) (hi.notMem_span h) 1
      refine ⟨f - f q • g, fun _ => ⟨by simp [hgq], ?_⟩⟩
      intro j hj
      by_cases e : j = i
      · subst j
        simp [hz _ hj, hfi]
      have hm : a j ∈ W := subset_span ⟨j, ⟨hj, e⟩, rfl⟩
      have hfj : f (a j) = 0 := LinearMap.congr_fun hf ⟨_, hm⟩
      simp [hz _ hj, e, hfj]
    exact ⟨0, fun hi => False.elim (h hi)⟩
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice ex
  exact ⟨φ, fun i hi => (hφ i hi).1, fun i hi => (hφ i hi).2⟩

/-- Equation (10) for coefficient numerators. One choice of duals
works for every parameter polynomial and every injective embedding
of the x-polynomials in a field. -/
theorem critical_injective [Fintype V] [Infinite K] [Field F]
    (ha : ∀ i ∈ s, a i ∈ Lin V K) (hn : ∀ i ∈ s, a i ≠ 0)
    (hq : Generic (Lin V K) s a q) (hs : I ⊆ s)
    (hc : I.card < finrank K (Lin V K)) (hi : LinearIndepOn K a (I : Set ι)) :
    ∃ φ : ι → MvPolynomial V K →ₗ[K] K,
      (∀ i ∈ I, φ i q = 0) ∧
      (∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0) ∧
      ∀ f : MvPolynomial V K →+* F, Function.Injective f →
      ∀ G : MvPolynomial ι (MvPolynomial V K),
      (∀ k, Allowed s (fun z => z ∈ numerators s a) k (G.coeff k)) →
      eval₂Hom (C.comp f) (solve s I a f φ) G = 0 → G = 0 := by
  obtain ⟨φ, hφ, hd⟩ := dual_exists hq hs hc hi
  refine ⟨φ, hφ, hd, ?_⟩
  intro f hf G hg he
  apply injective_numerator ha hq hg
  exact vanishes_of_substituted_zero hs φ hφ hd f hf
    (fun j hj => (map_ne_zero_iff f hf).mpr (hn _ (mem_sdiff.mp hj).1)) he

end
end TreeSwitchZero.Substitution
