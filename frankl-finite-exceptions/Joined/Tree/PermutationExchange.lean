module

public import Joined.MergerPoolSampling
public import Joined.Tree.ExactExchange

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem one_exchange_occupancy {m k : ℕ} {A : Row m} {x y : Fin m}
    (hA : A ∈ slice m k) (hx : x ∈ A) (hy : y ∉ A) :
    insert y (A.erase x) ∈ slice m k ∧ (A ∩ insert y (A.erase x)).card = k-1 := by
  have hc := (mem_powersetCard.mp hA).2
  have hsub := erase_subset x A
  have hI : A ∩ insert y (A.erase x) = A.erase x := by
    ext t
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨hta,ht⟩ => ht.resolve_left (fun h => hy (h ▸ hta)),
      fun ht => ⟨hsub ht,Or.inr ht⟩⟩
  rw [hI,card_erase_of_mem hx,hc]
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,rfl⟩
  rw [card_insert_of_notMem (fun h => hy (hsub h)),card_erase_of_mem hx,hc]
  have hk := card_pos.mpr ⟨x,hx⟩
  omega

/-- A transposition at any two fixed straddling positions of a uniform
order has the same law as a uniform selected-to-unselected exchange. -/
theorem fixed_position_exchange_law {m k : ℕ} {A : Row m} {x y : Fin m}
    (hA : A ∈ slice m k) (hx : x ∈ A) (hy : y ∉ A) (f : Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), |f (π • A) - f (π • insert y (A.erase x))|) =
      𝔼 X ∈ slice m k, 𝔼 u ∈ X, 𝔼 v ∈ univ \ X,
        |f X - f (insert v (X.erase u))| := by
  let F (P : Row m × Row m) := |f P.1 - f P.2|
  let c := 𝔼 π : Equiv.Perm (Fin m), F (π • A, π • insert y (A.erase x))
  have hl (u : Fin m) (hu : u ∈ A) (v : Fin m) (hv : v ∈ univ \ A) :
      (𝔼 π : Equiv.Perm (Fin m), F (π • A, π • insert v (A.erase u))) = c := by
    obtain ⟨hB,hB'⟩ := one_exchange_occupancy hA hu (mem_sdiff.mp hv).2
    obtain ⟨hC,hC'⟩ := one_exchange_occupancy hA hx hy
    rw [uniform_permuted_occupancy_pair hA hB hB' F]
    exact (uniform_permuted_occupancy_pair hA hC hC' F).symm
  have hperm (π : Equiv.Perm (Fin m)) :
      (𝔼 u ∈ A, 𝔼 v ∈ univ \ A, F (π • A, π • insert v (A.erase u))) =
        𝔼 u ∈ π • A, 𝔼 v ∈ univ \ (π • A), |f (π • A) - f (insert v ((π • A).erase u))| := by
    have eq (u v : Fin m) : π • insert v (A.erase u) =
        insert (π v) ((π • A).erase (π u)) := by
      rw [smul_finset_insert, ← sdiff_singleton_eq_erase, smul_finset_sdiff,
        smul_finset_singleton, sdiff_singleton_eq_erase]
      rfl
    simp only [F,eq]
    have hU : univ \ (π • A) = (univ \ A).image π := by
      change _ = (univ \ A).image (fun a => π • a)
      rw [image_smul, smul_finset_sdiff, smul_finset_univ]
    have hA' : π • A = A.image π := by
      change π • A = A.image (fun a => π • a)
      exact (image_smul ..).symm
    let H (u v : Fin m) := |f (π • A) - f (insert v ((π • A).erase u))|
    change (𝔼 u ∈ A, 𝔼 v ∈ univ \ A, H (π u) (π v)) =
      𝔼 u ∈ π • A, 𝔼 v ∈ univ \ (π • A), H u v
    rw [hA'] at hU
    conv_rhs =>
      rw [hA']
      enter [2,u]
      rw [hU]
    rw [expect_image π.injective.injOn]
    exact expect_congr rfl (fun u _ => (expect_image π.injective.injOn).symm)
  change c = _
  calc
    _ = 𝔼 u ∈ A, 𝔼 v ∈ univ \ A, 𝔼 π : Equiv.Perm (Fin m),
        F (π • A, π • insert v (A.erase u)) := by
      rw [expect_congr rfl (fun u hu => expect_congr rfl (hl u hu)),
        expect_const ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩,expect_const ⟨x,hx⟩]
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 u ∈ A, 𝔼 v ∈ univ \ A,
        F (π • A, π • insert v (A.erase u)) := by
      simp_rw [expect_comm (univ \ A) univ, expect_comm A univ]
    _ = _ := by
      rw [expect_congr rfl (fun π _ => hperm π)]
      exact uniform_permuted_row hA (fun X => 𝔼 u ∈ X, 𝔼 v ∈ univ \ X,
        |f X - f (insert v (X.erase u))|)

/-- The shifted-test exchange bound applies to any fixed positional
swap in the order, with no conditioning on the labels swapped. -/
theorem fixed_position_exchange_bound {m k : ℕ} {A : Row m} {x y : Fin m}
    (hA : A ∈ slice m k) (hx : x ∈ A) (hy : y ∉ A)
    (hm : 2 ≤ m) (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ : 0 < ρ) (hd : ρ*m ≤ (m : ℝ)-k)
    (f : Row m → ℝ) (hbound : ∀ X ∈ slice m k, |f X| ≤ 1)
    (hshift : ∀ X ∈ slice m k, ∀ a ∈ X, ∀ b ∉ X, a < b →
      f X ≤ f (rightShift X a b)) :
    (𝔼 π : Equiv.Perm (Fin m), |f (π • A) - f (π • insert y (A.erase x))|) ≤
      (2*Real.sqrt 2)/(ρ*Real.sqrt k) := by
  rw [fixed_position_exchange_law hA hx hy, ← exchange_straddling_law f]
  exact shifted_exchange_probability hm hk hkm ρ hρ hd f hbound hshift

end WindowTree
