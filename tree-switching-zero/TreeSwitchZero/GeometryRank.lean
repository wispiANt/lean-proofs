module

public import TreeSwitchZero.GeometryLift

@[expose] public section


/-!
# Rank bounds for projected arrangements

The full scaling test detects zero labels, including those obtained
from parallel forms after contraction. A rank-one separation test
detects a failure of spanning after deletion.
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset Submodule Module
noncomputable section
variable {ι K V : Type} [Field K]
variable {W : Submodule K (MvPolynomial V K)} {s : Finset ι} {a : ι → MvPolynomial V K}
  {p : MvPolynomial V K →ₗ[K] MvPolynomial V K}
  {r : MvPolynomial V K →ₐ[K] MvPolynomial V K} {b x : MvPolynomial V K} {d : ℕ}

lemma Cut.rank [Module.Finite K W] (hr : Cut W b r) (hb : b ≠ 0) :
    finrank K W ≤ finrank K (W.map r.toLinearMap) + 1 := by
  have h : W ≤ W.map r.toLinearMap ⊔ K ∙ b := by
    intro z hz
    obtain ⟨c, he⟩ := hr.sub z (hr.lin hz)
    exact mem_sup.mpr ⟨r z, ⟨z, hz, rfl⟩, c • b, mem_span_singleton.mpr ⟨c, rfl⟩,
      by rw [he, sub_add_cancel]⟩
  have he := finrank_sup_add_finrank_inf_eq (W.map r.toLinearMap) (K ∙ b)
  rw [finrank_span_singleton hb] at he
  exact (finrank_mono h).trans (he ▸ Nat.le_add_right _ _)

lemma Retraction.map_eq (hp : Retraction W p) : W.map p = W := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hp.into _ (hp.lin hz)
  · exact fun z hz => ⟨z, hz, hp.fix z hz⟩

lemma Retraction.nonzero (hp : Retraction W p) (ha : ∀ i ∈ s, a i ∈ W)
    (hd : s.card ≤ d + finrank K W)
    (hx : Bounds s a (scale p) d (tests W) x) (hn : x ≠ 0) :
    ∀ i ∈ s, a i ≠ 0 := by
  classical
  have h := hx.bound hn (test W p) ⟨p, hp.into, rfl⟩
  rw [test_mass W p s a (fun i hi => hp.lin (ha i hi))] at h
  change (scale p x).natDegree + finrank K (W.map p) ≤ _ at h
  rw [hp.map_eq, hx.hom, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
    (Polynomial.C_ne_zero.mpr hn), Polynomial.natDegree_X_pow, Polynomial.natDegree_C,
    add_zero] at h
  have he := eq_of_subset_of_card_le (filter_subset (fun i => p (a i) ≠ 0) s) (hd.trans h)
  intro i hi hz
  exact (mem_filter.mp (he.symm ▸ hi : i ∈ s.filter fun i => p (a i) ≠ 0)).2
    (by rw [hz, map_zero])

lemma Retraction.spanning [Module.Finite K W] (hp : Retraction W p)
    (ha : ∀ i ∈ s, a i ∈ W) (hx : Bounds s a (scale p) d (tests W) x) (hn : x ≠ 0) :
    W ≤ span K (a '' (s : Set ι)) := by
  classical
  intro z hz
  by_contra h
  let U := span K (a '' (s : Set ι))
  obtain ⟨φ, he, ho⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) h 1
  let f := φ.smulRight z
  have hf : ∀ y ∈ Lin V K, f y ∈ W := fun y _ => W.smul_mem (φ y) hz
  have ht := hx.bound hn (test W f) ⟨f, hf, rfl⟩
  rw [test_mass W f s a (fun i hi => hp.lin (ha i hi))] at ht
  have empty : (s.filter fun i => f (a i) ≠ 0) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi
    have hm : a i ∈ U := subset_span ⟨i, hi, rfl⟩
    have he' : φ (a i) = 0 := LinearMap.congr_fun he ⟨_, hm⟩
    simp [f, he']
  rw [empty, card_empty] at ht
  have hne : z ≠ 0 := fun e => h (by rw [e]; exact zero_mem _)
  have hmem : z ∈ W.map f := ⟨z, hz, by simp [f, ho]⟩
  have hpos : 0 < finrank K (W.map f) := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨⟨z, hmem⟩, 0, fun e => hne (congrArg Subtype.val e)⟩⟩
  change _ + finrank K (W.map f) ≤ 0 at ht
  omega

end
end TreeSwitchZero.Substitution
