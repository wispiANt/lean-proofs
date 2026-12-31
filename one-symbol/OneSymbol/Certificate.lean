module
public import OneSymbol.Transport

@[expose] public noncomputable section
namespace OneSymbol
open Finset Module
variable {n k l : ℕ} {K : Type} [Field K]

def Witness (E : Submodule K (Coeff K n)) (S U : Finset (Fin n)) : Prop :=
  ∃ f : Coeff K n, f ∈ E ∧ f S ≠ 0 ∧ Homogeneous f S.card ∧
    ∀ X, f X ≠ 0 → X ⊆ U

theorem witness_of_visible {F : Finset (Fin n → Fin k)} {v : Tests n k K}
    {U S : Finset (Fin n)} (hs : S ∈ visible (restricted (layers F v) U)) :
    Witness (layers F v) S U := by
  classical
  obtain ⟨f,hf⟩ := (mem_filter.mp hs).2
  refine ⟨piece Sᶜ.card f.val, piece_mem f.property.1 _, by simpa [piece] using hf, ?_, ?_⟩
  · intro X hx
    have he : Xᶜ.card = Sᶜ.card := by
      by_contra hn
      exact hx (by simp [piece,hn])
    rw [card_compl,card_compl] at he
    have := X.card_le_univ
    have := S.card_le_univ
    omega
  intro X hx
  by_contra hn
  exact hx (by simp [piece,f.property.2 X hn])

theorem shift_witness {E : Submodule K (Coeff K n)}
    (ideal : ∀ I f, f ∈ E → shift I f ∈ E) {S U I : Finset (Fin n)}
    (hw : Witness E S U) (hI : I ⊆ U) (hd : Disjoint S I) : Witness E (S ∪ I) U := by
  obtain ⟨f,hf,hs,hom,supp⟩ := hw
  refine ⟨shift I f,ideal I f hf,?_,?_,?_⟩
  · have e : (S ∪ I) \ I = S := by
      ext i
      simp only [mem_sdiff,mem_union]
      have : i ∈ S → i ∉ I := fun h => disjoint_left.mp hd h
      tauto
    simpa [shift,subset_union_right,e] using hs
  · intro X hx
    unfold shift at hx
    split at hx
    next hi =>
      have h := hom _ hx
      rw [card_union_of_disjoint hd,← h,card_sdiff_add_card_eq_card hi]
    next => contradiction
  intro X hx i hi
  by_cases h : i ∈ I
  · exact hI h
  have he : f (X \ I) ≠ 0 := by
    intro he
    exact hx (by simp [shift,he])
  exact supp _ he (mem_sdiff.mpr ⟨hi,h⟩)

theorem witness_transport {E : Submodule (RF n l) (Coeff (RF n l) n)}
    {S U : Finset (Fin n)} (g : Equiv.Perm (Fin n))
    (stable : ∀ f ∈ E, move g f ∈ E) (hw : Witness E S U) :
    Witness E (S.map g.toEmbedding) (U.map g.toEmbedding) := by
  obtain ⟨f,hf,hs,hom,supp⟩ := hw
  have inv (T : Finset (Fin n)) :
      (T.map g.toEmbedding).map g.symm.toEmbedding = T := by
    ext i
    simp
  have nz (T : Finset (Fin n)) (ht : move g f T ≠ 0) :
      f (T.map g.symm.toEmbedding) ≠ 0 := by
    intro h
    exact ht (by simp [move,h])
  refine ⟨move g f,stable _ hf,?_,?_,?_⟩
  · simp [move,inv,hs]
  · intro T ht
    simpa using hom _ (nz T ht)
  intro T ht
  apply (map_subset_map (f := g.symm.toEmbedding)).mp
  rw [inv]
  exact supp _ (nz T ht)

/-- The algebraic conversion, including the dimension and record mass bounds, with the given site action. -/
theorem certificate (hk : 3 ≤ k) (G : Subgroup (Equiv.Perm (Fin n)))
    (F : Finset (Fin n → Fin k)) (h : Agrees F) (hg : StableWords G F) :
    ∃ E : Submodule (RF n (k-2)) (Coeff (RF n (k-2)) n),
      (∀ I f, f ∈ E → shift I f ∈ E) ∧
      (∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0) ∧
      (∀ g ∈ G, ∀ f ∈ E, move g f ∈ E) ∧
      (∀ d f, f ∈ E → piece d f ∈ E) ∧
      (∀ U S, S ∈ visible (restricted E U) → Witness E S U) ∧
      F.card ≤ ∑ U : Finset (Fin n), (k-2)^(n-U.card) *
        finrank (RF n (k-2)) (restricted E U) ∧
      (F.card : ℝ) / (k : ℝ)^n ≤ ∑ U : Finset (Fin n),
        (1 / (k : ℝ))^U.card * (1 - 2 / (k : ℝ))^(n - U.card) *
          (visible (restricted E U)).card := by
  let : NeZero (k-2) := ⟨by omega⟩
  let e : Letters k (k-2) := Fintype.equivOfCardEq (by simp; omega)
  have hd := concrete_dimension e F
  exact ⟨layers F (generic e),fun I _ hf => shift_closed hf I,
    fun _ hf _ hj => layers_square_zero h hf hj,
    fun _ ha _ hf => move_layers hg ha e hf,fun d _ hf => piece_mem hf d,
    fun _ _ => witness_of_visible, hd,record_mass (by omega) F _ hd⟩

end OneSymbol
