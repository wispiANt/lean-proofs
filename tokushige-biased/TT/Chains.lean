module

public import TT.Padding
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Average a chain over permutations. Every rank has uniform marginals. -/
namespace TT
open Finset
noncomputable section
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

theorem transitive {X Y : PointSet n} (h : X.card = Y.card) :
    ∃ σ : Perm n, X.map σ.toEmbedding = Y := by
  let f : {x // x ∈ X} ≃ {x // x ∈ Y} := Fintype.equivOfCardEq (by simpa using h)
  let g : {x // x ∉ X} ≃ {x // x ∉ Y} := Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl,h])
  let σ := Equiv.subtypeCongr f g
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change σ x ∈ Y
  simpa [σ,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx] using (f ⟨x,hx⟩).property

def seen (E : Family n) (X : PointSet n) : ℝ := if X ∈ E then 1 else 0
def weightAt (n j : ℕ) : ℝ := n.choose j * wt n j
def score (E : Family n) (C : ℕ → PointSet n) (σ : Perm n) (m : ℕ) :=
  ∑ j ∈ range m, weightAt n j * seen E ((C j).map σ.toEmbedding)

theorem average (E : Family n) (C : ℕ → PointSet n) (m : ℕ)
    (hc : ∀ j < m, (C j).card = j) (he : ∀ X ∈ E, X.card < m) :
    (∑ σ : Perm n, score E C σ m) = Fintype.card (Perm n) * mass Q E := by
  have hs (σ : Perm n) : (∑ X ∈ E, atom X) =
      ∑ j ∈ range m, ∑ X ∈ (univ : PointSet n).powersetCard j,
        wt n j * seen E (X.map σ.toEmbedding) := by
    rw [← sum_fiberwise_of_maps_to (g := card) (t := range m)
      (fun X hx => mem_range.mpr (he X hx))]
    apply sum_congr rfl
    intro j _
    let S := (univ : PointSet n).powersetCard j
    have heq : E.filter (fun X => X.card = j) = S.filter (fun X => X ∈ E) := by
      ext X; simp [S,and_comm]
    rw [heq,sum_filter]
    symm
    apply sum_bij (fun X _ => X.map σ.toEmbedding)
    · intro X hx; simpa [S] using hx
    · intro X _ Y _ h; exact map_injective _ h
    · intro Y hy
      refine ⟨Y.map σ.symm.toEmbedding,by simpa [S] using hy,?_⟩
      ext x; simp
    intro X hx
    have hh := (mem_powersetCard.mp hx).2
    simp [seen,atom,hh,mul_ite]
  rw [mass_atom,← nsmul_eq_mul,← card_univ,← sum_const]
  refine Eq.trans ?_ (sum_congr rfl fun σ _ => (hs σ).symm)
  unfold score
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  conv_rhs => rw [sum_comm]
  let v := ∑ σ : Perm n, wt n j * seen E ((C j).map σ.toEmbedding)
  trans ∑ _X ∈ (univ : PointSet n).powersetCard j, v
  · rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
    unfold v weightAt
    simp only [← mul_sum,mul_assoc]
  apply sum_congr rfl
  intro X hx
  obtain ⟨τ,ht⟩ := transitive ((mem_powersetCard.mp hx).2.trans (hc j (mem_range.mp hj)).symm)
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  rw [← ht,map_map]
  rfl
end
end TT
