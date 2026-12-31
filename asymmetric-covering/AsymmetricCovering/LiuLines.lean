module
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Liu Lemma 4.2. At any other coordinate the allowed spaces on
one support must together span the plane. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section

variable {K E I H J : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]

theorem line_maximal (he : finrank K E = 2) {L A : Submodule K E}
    (hL : finrank K L = 1) (ha : A ≠ ⊤) (hl : L ≤ A) : L = A := by
  have h1 := Submodule.finrank_mono hl
  have h2 := A.finrank_le
  have h3 : finrank K A ≠ finrank K E := fun h => ha (Submodule.eq_top_of_finrank_eq h)
  exact Submodule.eq_of_le_of_finrank_eq hl (by omega)

variable (S : H → J → Finset I) (L : J → Submodule K E)

def allowed (i : I) (z : H) : Submodule K E :=
  if h : ∃ j, i ∈ S z j then L h.choose else ⊤

omit [FiniteDimensional K E] in
theorem own (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    {i : I} {y : H} {j : J} (hi : i ∈ S y j) : allowed S L i y = L j := by
  have h : ∃ k, i ∈ S y k := ⟨j,hi⟩
  rw [allowed,dite_eq_left h,hd y h.choose j i h.choose_spec hi]

theorem span_elsewhere (he : finrank K E = 2)
    (hl : ∀ j, finrank K (L j) = 1) (hin : Function.Injective L)
    (hs : ∀ y z j k, S y j ⊆ S z k → y = z)
    {y z : H} (hy : y ≠ z) (j : J) (hne : (S y j).Nonempty)
    (A : Submodule K E) (ha : ∀ i ∈ S y j, allowed S L i z ≤ A) :
    A = ⊤ := by
  by_contra ht
  have aux (i : I) (hi : i ∈ S y j) : ∃ k, i ∈ S z k ∧ L k = A := by
    have h := ha i hi
    unfold allowed at h
    split at h
    · rename_i h'
      exact ⟨_,h'.choose_spec,line_maximal he (hl _) ht h⟩
    · exact False.elim (ht (top_unique h))
  obtain ⟨i,hi⟩ := hne
  obtain ⟨k,_,hk⟩ := aux i hi
  apply hy
  apply hs y z j k
  intro a ha'
  obtain ⟨m,hm,heq⟩ := aux a ha'
  rwa [← hin (heq.trans hk.symm)]

def clip (A : Submodule K E) : E →ₗ[K] E :=
  A.subtype.comp (A.projectionOnto _ A.exists_isCompl.choose_spec)

omit [FiniteDimensional K E] in
theorem clip_mem (A : Submodule K E) (x : E) : clip A x ∈ A :=
  (A.projectionOnto _ A.exists_isCompl.choose_spec x).property

omit [FiniteDimensional K E] in
theorem clip_fix (A : Submodule K E) (x : E) (hx : x ∈ A) : clip A x = x := by
  have h := Submodule.projectionOnto_apply_left A.exists_isCompl.choose_spec (⟨x,hx⟩ : A)
  exact congrArg (fun u : A => (u : E)) h

def rowSum (s : Finset I) (z : H) : (s → E) →ₗ[K] E :=
  ∑ i : s, (clip (allowed S L i z)).comp (LinearMap.proj i)

omit [FiniteDimensional K E] in
theorem row_contains (s : Finset I) (z : H) (i : I) (hi : i ∈ s) :
    allowed S L i z ≤ LinearMap.range (rowSum S L s z) := by
  intro x hx
  let a : s := ⟨i,hi⟩
  refine ⟨fun b => if b = a then x else 0,?_⟩
  rw [rowSum,LinearMap.sum_apply,sum_eq_single a]
  · simp only [LinearMap.comp_apply,LinearMap.proj_apply,ite_true]
    exact clip_fix _ _ hx
  · intro b _ h
    simp [h]
  · simp

def block (i : I) : (H → E) →ₗ[K] H → E :=
  LinearMap.pi (fun z => (clip (allowed S L i z)).comp (LinearMap.proj z))

def blockSum (s : Finset I) : (s → H → E) →ₗ[K] H → E :=
  ∑ i : s, (block S L i).comp (LinearMap.proj i)

omit [FiniteDimensional K E] in
theorem blockSum_apply (s : Finset I) (u : s → H → E) (z : H) :
    blockSum S L s u z = rowSum S L s z (fun i => u i z) := by
  change (LinearMap.proj (R := K) z) (blockSum S L s u) = _
  rw [blockSum,rowSum,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  rfl

theorem block_image (he : finrank K E = 2)
    (hl : ∀ j, finrank K (L j) = 1) (hin : Function.Injective L)
    (hs : ∀ y z j k, S y j ⊆ S z k → y = z)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    (y : H) (j : J) (hne : (S y j).Nonempty) (x : H → E) :
    x ∈ LinearMap.range (blockSum S L (S y j)) ↔ x y ∈ L j := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [blockSum_apply,rowSum,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.comp_apply,own S L hd i.property]
    exact clip_mem _ _
  · intro hx
    have h (z : H) : x z ∈ LinearMap.range (rowSum S L (S y j) z) := by
      by_cases hz : y = z
      · subst z
        obtain ⟨i,hi⟩ := hne
        have hc := row_contains S L (S y j) y i hi
        rw [own S L hd hi] at hc
        exact hc hx
      · rw [span_elsewhere S L he hl hin hs hz j hne _ (row_contains S L (S y j) z)]
        exact Submodule.mem_top
    have hh (z : H) : ∃ u, rowSum S L (S y j) z u = x z := h z
    choose u hu using hh
    refine ⟨fun i z => u z i,funext fun z => ?_⟩
    rw [blockSum_apply]
    exact hu z

end
end AsymmetricCovering.Liu
