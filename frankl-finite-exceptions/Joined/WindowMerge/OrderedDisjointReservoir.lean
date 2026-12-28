module

public import Joined.WindowMerge.DisjointRowsSpectral
public import Joined.WindowMerge.OrderedReservoir
public import Joined.WindowMerge.PoolUniform

@[expose] public section

open scoped BigOperators
open Last.Lev

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

noncomputable section

variable {A B O Λ : Type*}
variable [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]

private def complement_order (e : (A ⊕ (B ⊕ O)) ≃ Λ) :
    (B ⊕ O) ≃ ((Finset.univ \ Finset.univ.image (e ∘ Sum.inl)) : Finset Λ) := by
  let f : B ⊕ O → Λ := e ∘ Sum.inr
  refine (Equiv.ofInjective f (e.injective.comp Sum.inr_injective)).trans (Set.equivOfEq ?_)
  ext x
  simp only [Set.mem_range, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
    true_and, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩ ⟨a, h⟩
    have := e.injective h
    simp at this
  · intro h
    obtain ⟨q, rfl⟩ := e.surjective x
    rcases q with a | q
    · exact (h ⟨a, rfl⟩).elim
    · exact ⟨q, rfl⟩

/-- Given the left reservoir in a uniform ordering, the right reservoir
is uniform among subsets of its complement. -/
theorem ordered_disjoint_reservoir_pairing
    [Nonempty ((A ⊕ (B ⊕ O)) ≃ Λ)] (F G : Finset Λ → ℝ) :
    let I : Finset Λ := Finset.univ
    let a := Fintype.card A
    let b := Fintype.card B
    (𝔼 e : (A ⊕ (B ⊕ O)) ≃ Λ,
      F (Finset.univ.image (e ∘ Sum.inl)) *
        G (Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl))) =
      realExpect (I.powersetCard a) (fun U => F U * dis I b G U) := by
  intro I a b
  let E := (A ⊕ (B ⊕ O)) ≃ Λ
  let L (e : E) := Finset.univ.image (e ∘ Sum.inl)
  let R (e : E) := Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl)
  have hR (e : E) :
      (𝔼 p : Equiv.Perm (B ⊕ O),
        G (Finset.univ.image (e ∘ Sum.inr ∘ p ∘ Sum.inl))) =
        dis I b G (L e) := by
    let K := I \ L e
    let W : Finset (B ⊕ O) := (Finset.univ : Finset B).map ⟨Sum.inl, Sum.inl_injective⟩
    let j : K ↪ Λ := ⟨Subtype.val, Subtype.val_injective⟩
    let k : (B ⊕ O) ≃ K := complement_order e
    have : Nonempty ((B ⊕ O) ≃ K) := ⟨k⟩
    have hcard : W.card = b := by simp [W, b]
    have hK : (Finset.univ : Finset K).map j = K := by ext x; simp [j]
    have hU : ((Finset.univ : Finset K).powersetCard b).map
        (Finset.mapEmbedding j).toEmbedding = K.powersetCard b := by
      rw [← Finset.powersetCard_map, hK]
    have havg := ordered_image_uniform W (fun U => G (U.map j))
    rw [hcard] at havg
    have hl :
        (𝔼 p : Equiv.Perm (B ⊕ O), G (Finset.univ.image (e ∘ Sum.inr ∘ p ∘ Sum.inl))) =
          𝔼 q : (B ⊕ O) ≃ K, G ((W.image q).map j) := by
      apply Fintype.expect_equiv (Equiv.equivCongr (Equiv.refl _) k)
      intro p
      congr 1
      ext x
      simp only [W, Finset.map_eq_image, Finset.image_image]
      rfl
    rw [hl, Fintype.expect_eq_sum_div_card, havg]
    rw [dis_apply, Finset.expect_eq_sum_div_card]
    change _ = (∑ V ∈ K.powersetCard b, G V) / (K.powersetCard b).card
    rw [← hU, Finset.sum_map, Finset.card_map]
    rfl
  have htransport (p : Equiv.Perm (B ⊕ O)) :
      (𝔼 e : E, F (L e) * G (Finset.univ.image (e ∘ Sum.inr ∘ p ∘ Sum.inl))) =
        𝔼 e : E, F (L e) * G (R e) := by
    let k := Equiv.sumCongr (Equiv.refl A) p
    apply Fintype.expect_equiv (Equiv.equivCongr k.symm (Equiv.refl Λ))
    intro e
    rfl
  change (𝔼 e : E, F (L e) * G (R e)) = _
  calc
    _ = 𝔼 p : Equiv.Perm (B ⊕ O), 𝔼 e : E,
        F (L e) * G (Finset.univ.image (e ∘ Sum.inr ∘ p ∘ Sum.inl)) := by
          simp_rw [htransport, Fintype.expect_const]
    _ = 𝔼 e : E, F (L e) * dis I b G (L e) := by
      rw [Finset.expect_comm]
      simp_rw [← Finset.mul_expect, hR]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card]
      let W : Finset (A ⊕ (B ⊕ O)) := (Finset.univ : Finset A).map ⟨Sum.inl, Sum.inl_injective⟩
      have hW : W.card = a := by simp [W, a]
      have he (e : E) : W.image e = L e := by
        simp only [W, L, Finset.map_eq_image, Finset.image_image]
        rfl
      have h := ordered_image_uniform W (fun U => F U * dis I b G U)
      simp_rw [he, hW] at h
      simpa only [realExpect, Finset.expect_eq_sum_div_card, I, E] using h

end
end WindowMerge
