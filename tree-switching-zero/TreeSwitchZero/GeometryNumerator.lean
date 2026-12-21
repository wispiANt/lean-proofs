module

public import TreeSwitchZero.GeometryRegular
public import TreeSwitchZero.SubstitutionFormula

@[expose] public section


/-!
# Injectivity for the numerator span

A basis spans the space of linear forms. Its image under any test
therefore spans the image of that space, even after discarding all
zero terms. This gives the degree bound for a complementary product,
then for every coefficient in the numerator span of Wu–Yang (10).
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset Submodule Module
noncomputable section
variable {ι K V : Type} [Field K] [DecidableEq ι]
variable {s B I : Finset ι} {a : ι → MvPolynomial V K} {q x : MvPolynomial V K}

omit [DecidableEq ι] in
lemma basis_mass (ha : ∀ i ∈ B, a i ∈ Lin V K)
    (hb : Lin V K ≤ span K (a '' (B : Set ι))) (t : Test (MvPolynomial V K))
    (ht : t ∈ tests (Lin V K)) : t.rank ≤ t.mass B a := by
  classical
  obtain ⟨f, _, rfl⟩ := ht
  rw [test_mass _ _ _ _ ha]
  let S := B.filter fun i => f (a i) ≠ 0
  have h : (Lin V K).map f ≤ span K ((f ∘ a) '' (S : Set ι)) := by
    apply (map_mono hb).trans
    rw [map_span, Set.image_image]
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases he : f (a i) = 0
    · change f (a i) ∈ span K ((f ∘ a) '' (S : Set ι))
      rw [he]
      exact zero_mem _
    exact subset_span ⟨i, mem_filter.mpr ⟨hi, he⟩, rfl⟩
  have hfin := S.finite_toSet.image (f ∘ a)
  have := Module.Finite.span_of_finite K hfin
  exact (finrank_mono h).trans ((finrank_span_le_ncard _ hfin).trans
    ((Set.ncard_image_le S.finite_toSet).trans (by rw [Set.ncard_coe_finset])))

/-- The coefficient space in the common-denominator representation. -/
def numerators (s : Finset ι) (a : ι → MvPolynomial V K) :
    Submodule K (MvPolynomial V K) :=
  span K {z | ∃ B ⊆ s, B.card = finrank K (Lin V K) ∧
    Lin V K ≤ span K (a '' (B : Set ι)) ∧ z = ∏ i ∈ s \ B, a i}

lemma bounds_numerator (ha : ∀ i ∈ s, a i ∈ Lin V K) (hx : x ∈ numerators s a) :
    Bounds s a (scale LinearMap.id) (s.card - finrank K (Lin V K)) (tests (Lin V K)) x := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨B, hs, hc, hb, rfl⟩ := hz
    refine bounds_complement hs (by rw [card_sdiff_of_subset hs, hc]) ?_
      (basis_mass (fun i hi => ha _ (hs hi)) hb)
    intro i hi
    simp [scale_lin LinearMap.id (ha i hi)]
  | zero => exact bounds_zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul c z _ hz =>
    rw [smul_eq_C_mul]
    apply hz.mul_const (by simp [scale])
    rintro _ ⟨f, _, rfl⟩
    simp [test, scale]

variable [Fintype V] [Infinite K]

theorem injective_numerator (ha : ∀ i ∈ s, a i ∈ Lin V K)
    (hq : Generic (Lin V K) s a q)
    {G : MvPolynomial ι (MvPolynomial V K)}
    (hg : ∀ k, Allowed s (fun z => z ∈ numerators s a) k (G.coeff k))
    (hv : Vanishes a (relations K s a q) G) : G = 0 :=
  injective_bounds (d := s.card - finrank K (Lin V K)) ha hq (by omega)
    (fun k => ⟨bounds_numerator ha (hg k).1, (hg k).2⟩) hv

end
end TreeSwitchZero.Substitution
