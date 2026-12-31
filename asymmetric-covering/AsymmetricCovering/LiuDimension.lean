module
public import AsymmetricCovering.LiuLines
public import AsymmetricCovering.LiuSolve

/-! Rank-nullity for the supported maps and their simultaneous completion. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section
variable {K E I H J : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype H]
variable (S : H → J → Finset I) (L : J → Submodule K E)

theorem block_rank (he : finrank K E = 2)
    (hl : ∀ j, finrank K (L j) = 1) (hin : Function.Injective L)
    (hs : ∀ y z j k, S y j ⊆ S z k → y = z)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    (y : H) (j : J) (hne : (S y j).Nonempty) :
    finrank K (LinearMap.ker (blockSum S L (S y j))) =
      ((S y j).card - 1) * (Fintype.card H * 2) + 1 := by
  let f : (H → E) →ₗ[K] E ⧸ L j := (L j).mkQ.comp (LinearMap.proj y)
  have hr : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr ((L j).mkQ_surjective.comp (LinearMap.proj_surjective y))
  have him : LinearMap.range (blockSum S L (S y j)) = LinearMap.ker f := by
    ext x
    rw [block_image S L he hl hin hs hd y j hne,LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero (L j)).symm
  have hq := (L j).finrank_quotient_add_finrank
  rw [hl,he] at hq
  have hu : finrank K (H → E) = Fintype.card H * 2 := by
    simp [finrank_pi_fintype,he]
  have hf := f.finrank_range_add_finrank_ker
  rw [hr,finrank_top,hu] at hf
  have hb := (blockSum S L (S y j)).finrank_range_add_finrank_ker
  rw [him,finrank_pi_fintype,hu,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at hb
  have hp : 1 ≤ (S y j).card := card_pos.mpr hne
  rw [Nat.sub_mul,one_mul]
  have hm := Nat.mul_le_mul_right (Fintype.card H * 2) hp
  rw [one_mul] at hm
  omega

def extend (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module K X]
    (s : Finset I) : (s → X) →ₗ[K] (I → X) :=
  ∑ i : s, (LinearMap.single K (fun _ : I => X) i.val).comp (LinearMap.proj i)

theorem extend_injective {X : Type} [AddCommGroup X] [Module K X] (s : Finset I) :
    Function.Injective (extend K (X := X) s) := by
  have hh (v : s → X) (i : s) : extend K s v i = v i := by
    change (LinearMap.proj (R := K) (i : I)) (extend K s v) = _
    rw [extend,LinearMap.sum_apply,map_sum,sum_eq_single i]
    · simp
    · intro j _ h
      have hne : (i : I) ≠ j := fun h' => h (Subtype.ext h'.symm)
      simp [hne]
    · simp
  intro v w hv
  exact funext fun i => by rw [← hh v i,hv,hh]

variable [Fintype K] [Fintype I] [Fintype J] [Finite E]
  {W : Type} [AddCommGroup W] [Module K W] [Fintype W] [Module.Finite K W]

theorem complete_blocks (he : finrank K E = 2)
    (hl : ∀ j, finrank K (L j) = 1) (hin : Function.Injective L)
    (hs : ∀ y z j k, S y j ⊆ S z k → y = z)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    {R : ℕ} (hr : 0 < R) (hc : ∀ y j, (S y j).card = R)
    (hw : finrank K W = (R - 1) * (Fintype.card H * 2) + 1) :
    ∃ (C : (I → H → E) →ₗ[K] W) (B : Finset (H × J)),
      B.card * (Fintype.card K - 1) ≤ Fintype.card H * Fintype.card J ∧
      ∀ y j, (y,j) ∉ B → ∀ x : H → E, x y ∈ L j → ∀ c : W,
        ∃ u : S y j → H → E,
          blockSum S L (S y j) u = x ∧ C (extend K (S y j) u) = c := by
  let D := fun a : H × J => (S a.1 a.2 → H → E)
  let P := fun a : H × J => blockSum S L (S a.1 a.2)
  let A := fun a : H × J => extend K (X := H → E) (S a.1 a.2)
  have hne (y : H) (j : J) : (S y j).Nonempty := card_pos.mp (by rw [hc]; exact hr)
  have h (a : H × J) : finrank K W = finrank K (LinearMap.ker (P a)) := by
    rw [hw,block_rank S L he hl hin hs hd a.1 a.2 (hne _ _),hc]
  obtain ⟨C,B,hb,hh⟩ := solve_supports (D := D) P A (fun _ => extend_injective _) h
  rw [Fintype.card_prod] at hb
  refine ⟨C,B,hb,fun y j hj x hx => hh (y,j) hj x ?_⟩
  exact (block_image S L he hl hin hs hd y j (hne y j) x).mpr hx

end
end AsymmetricCovering.Liu
