module

public import Joined.WindowMerge.PoolSampling

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

section ArbitraryPositions

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
  [Nonempty (β ≃ γ)]

/-- Marking a fixed set of positions in a uniform ordering gives the uniform slice of its size. -/
theorem ordered_image_uniform (T : Finset β) (f : Finset γ → ℝ) :
    (∑ p : β ≃ γ, f (T.image p)) / (Fintype.card (β ≃ γ) : ℝ) =
      (∑ U ∈ (Finset.univ : Finset γ).powersetCard T.card, f U) /
        ((Finset.univ : Finset γ).powersetCard T.card).card := by
  let P := β ≃ γ
  let S := (Finset.univ : Finset γ).powersetCard T.card
  let image (p : P) : Finset γ := T.image p
  let m (U : Finset γ) := ∑ p : P, if image p = U then (1 : ℝ) else 0
  have hmem (p : P) : image p ∈ S :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_image_of_injective _ p.injective⟩
  have hmap (p : P) (e : Equiv.Perm γ) : image (p.trans e) = (image p).map e.toEmbedding := by
    simp only [image, Finset.map_eq_image, Finset.image_image]
    rfl
  have hconst (U V : Finset γ) (hu : U ∈ S) (hv : V ∈ S) : m U = m V := by
    have hcard := (Finset.mem_powersetCard.mp hu).2.trans (Finset.mem_powersetCard.mp hv).2.symm
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U V hcard
    let de : P ≃ P := Equiv.equivCongr (Equiv.refl _) e
    unfold m
    apply Fintype.sum_equiv de
    intro p
    have hde : de p = p.trans e := by ext a; rfl
    rw [hde, hmap, ← he]
    simp only [(Finset.map_injective e.toEmbedding).eq_iff]
  have hsum (g : Finset γ → ℝ) : (∑ U ∈ S, m U * g U) = ∑ p : P, g (image p) := by
    simp only [m, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single_of_mem (image p) (hmem p)]
    · simp
    · intro U _ hU
      simp [Ne.symm hU]
  let p₀ : P := Classical.choice inferInstance
  let μ := m (image p₀)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_, hmem p₀⟩
  have hcount : (S.card : ℝ) * μ = Fintype.card P := by
    have h := hsum (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
    rwa [Finset.sum_congr rfl (fun U hU => hconst U _ hU (hmem p₀)),
      Finset.sum_const, nsmul_eq_mul] at h
  have hscale : μ = (Fintype.card P : ℝ) / S.card :=
    (eq_div_iff (by exact_mod_cast hS.ne')).mpr (by simpa [mul_comm] using hcount)
  change (∑ p : P, f (image p)) / (Fintype.card P : ℝ) = (∑ U ∈ S, f U) / S.card
  rw [← hsum f, Finset.sum_congr rfl (fun U hU => by rw [hconst U _ hU (hmem p₀)]),
    ← Finset.mul_sum, ← hcount]
  have hP : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hμ : μ ≠ 0 := by intro h; simp [h] at hcount; exact hP hcount.symm
  field_simp
  simp [μ, mul_comm]

end ArbitraryPositions

/-- The reference pool from uniformly ordered distinct labels is the uniform cardinality slice. -/
theorem reference_pool_uniform [Nonempty (PoolPositions K I O ≃ α)] (f : Finset α → ℝ) :
    poolExpect (K := K) (I := I) (O := O) f 1 =
      (∑ U ∈ (Finset.univ : Finset α).powersetCard (K + Fintype.card I), f U) /
        ((Finset.univ : Finset α).powersetCard (K + Fintype.card I)).card := by
  let T : Finset (PoolPositions K I O) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hT : T.card = K + Fintype.card I := by simp [T]
  have himage (p : PoolPositions K I O ≃ α) : T.image p = referencePool p := by
    simp only [T, Finset.map_eq_image, Finset.image_image]
    rfl
  have h := ordered_image_uniform T f
  rw [hT] at h
  simp_rw [himage] at h
  change (∑ p : PoolPositions K I O ≃ α, f (referencePool p) * 1) /
    (Fintype.card (PoolPositions K I O ≃ α) : ℝ) = _
  simpa using h

end

end WindowMerge
