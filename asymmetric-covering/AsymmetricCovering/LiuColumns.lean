module
public import AsymmetricCovering.LiuDimension

/-! From completed supports to binary syndrome representatives. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section
variable {K E I H J : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype H] [AddCommGroup H]
variable (S : H → J → Finset I) (L : J → Submodule K E)
  {W : Type} [AddCommGroup W] [Module K W]

def column (a : I → H) (C : (I → H → E) →ₗ[K] W) (p : I × (H → E)) :
    H × (H → E) × W :=
  (a p.1,block S L p.1 p.2,C (LinearMap.single K (fun _ : I => H → E) p.1 p.2))

def represented {D G : Type} [AddCommMonoid G] (R : ℕ) (v : D → G) (g : G) :=
  ∃ t : Finset D, t.card = R ∧ ∑ d ∈ t, v d = g

omit [FiniteDimensional K E] [Fintype H] in
theorem hit (a : I → H) (C : (I → H → E) →ₗ[K] W) (s : Finset I) (u : s → H → E) :
    represented s.card (column S L a C)
      (∑ i : s, a i,blockSum S L s u,C (extend K s u)) := by
  let f := fun i : s => ((i : I),u i)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  refine ⟨univ.image f,by rw [card_image_of_injective _ hf,card_univ,Fintype.card_coe],?_⟩
  rw [sum_image hf.injOn]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change _ = blockSum S L s u
      rw [blockSum,LinearMap.sum_apply]
      rfl
    · rw [Prod.snd_sum]
      change _ = C (extend K s u)
      rw [extend,LinearMap.sum_apply,map_sum]
      rfl

variable [Fintype K] [Fintype I] [Fintype J] [Finite E]
  [Fintype W] [Module.Finite K W]

theorem column_coverage (a : I → H) (ha : ∀ y j, ∑ i : S y j, a i = y)
    (he : finrank K E = 2)
    (hl : ∀ j, finrank K (L j) = 1) (hin : Function.Injective L)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    {R : ℕ} (hr : 0 < R) (hc : ∀ y j, (S y j).card = R)
    (hw : finrank K W = (R - 1) * (Fintype.card H * 2) + 1) :
    ∃ (v : I × (H → E) → H × (H → E) × W) (B : Finset (H × J)),
      B.card * (Fintype.card K - 1) ≤ Fintype.card H * Fintype.card J ∧
      ∀ y j, (y,j) ∉ B → ∀ x : H → E, x y ∈ L j → ∀ c : W,
        represented R v (y,x,c) := by
  have hs : ∀ y z j k, S y j ⊆ S z k → y = z := by
    intro y z j k h
    have heq := eq_of_subset_of_card_le h (by rw [hc,hc])
    let hh (s : Finset I) := ∑ i : s, a i
    exact (ha y j).symm.trans ((congrArg hh heq).trans (ha z k))
  obtain ⟨C,B,hb,h⟩ := complete_blocks S L he hl hin hs hd hr hc hw
  refine ⟨column S L a C,B,hb,?_⟩
  intro y j hj x hx c
  obtain ⟨u,hu,hc'⟩ := h y j hj x hx c
  have hv := hit S L a C (S y j) u
  rw [hc,ha,hu,hc'] at hv
  exact hv

end
end AsymmetricCovering.Liu
