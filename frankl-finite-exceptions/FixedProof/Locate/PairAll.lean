module

public import FixedProof.Locate.Perms
public import Joined.Last.Pair
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Two disjoint sets under a uniform permutation

`Last.pair_bound` for permutations of all labels: add 18432 labels on the other side.
-/

open Finset
open scoped BigOperators Pointwise

namespace Locate

variable {n m : ℕ}

private def up (m n : ℕ) : Fin n ↪ Fin (m + n) := ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩

lemma avg_lift (G : Equiv.Perm (Fin (m + n)) → ℝ) (K : Equiv.Perm (Fin n) → ℝ)
    (h : ∀ σ ∈ Last.sides (m + n) m, ∀ ρ : Equiv.Perm (Fin n), (∀ x, σ (Fin.natAdd m x) = Fin.natAdd m (ρ x)) → G σ = K ρ) :
    Last.avg (m + n) m G = 𝔼 π, K π := by
  have ups : ∀ y : Fin (m + n), ¬ y.val < m → ∃ x : Fin n, Fin.natAdd m x = y := fun y hy =>
    ⟨⟨y.val - m, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  let ex : Equiv.Perm (Fin n) → Equiv.Perm (Fin (m + n)) := fun π => π.viaFintypeEmbedding (up m n)
  have ex1 : ∀ π x, ex π (Fin.natAdd m x) = Fin.natAdd m (π x) := fun π x => Equiv.Perm.viaFintypeEmbedding_apply_image _ (up m n) x
  have ex2 : ∀ π, ∀ y : Fin (m + n), y.val < m → ex π y = y := fun π y hy => Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
    rintro ⟨x, rfl⟩; change (Fin.natAdd m x).val < m at hy; simp only [Fin.val_natAdd] at hy; omega)
  have ex3 : ∀ π, ex π ∈ Last.sides (m + n) m := fun π y => by
    by_cases hy : y.val < m
    · rw [ex2 π y hy]
    · obtain ⟨x, rfl⟩ := ups y hy
      rw [ex1]; simp
  have res : ∀ σ ∈ Last.sides (m + n) m, ∃ ρ : Equiv.Perm (Fin n), ∀ x, σ (Fin.natAdd m x) = Fin.natAdd m (ρ x) := fun σ hσ => by
    have : ∀ x : Fin n, ∃ y : Fin n, Fin.natAdd m y = σ (Fin.natAdd m x) := fun x => ups _ (by
      rw [Last.mem_sides.1 hσ]; simp)
    choose f hf using this
    have inj : Function.Injective f := fun x y e => by
      have : σ (Fin.natAdd m x) = σ (Fin.natAdd m y) := by rw [← hf, ← hf, e]
      exact Fin.natAdd_injective n m (σ.injective this)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), fun x => (hf x).symm⟩
  calc _ = 𝔼 _π : Equiv.Perm (Fin n), Last.avg (m + n) m G := (Fintype.expect_const _).symm
    _ = 𝔼 π, Last.avg (m + n) m fun σ => G (σ * ex π) := expect_congr rfl fun π _ => (Last.avg_mul_right (ex3 π) G).symm
    _ = Last.avg (m + n) m fun σ => 𝔼 π, G (σ * ex π) := (Last.avg_comm _ _).symm
    _ = Last.avg (m + n) m fun _ => 𝔼 π, K π := Last.avg_congr fun σ hσ => by
        obtain ⟨ρ, hρ⟩ := res σ hσ
        rw [← Fintype.expect_equiv (Equiv.mulLeft ρ) (fun π => K (ρ * π)) K fun π => rfl]
        refine expect_congr rfl fun π _ => h _ ((Last.sides (m + n) m).mul_mem hσ (ex3 π)) _ fun x => ?_
        rw [Equiv.Perm.mul_apply, ex1, hρ, Equiv.Perm.mul_apply]
    _ = _ := by rw [Last.avg_eq]; exact Fintype.expect_const _

theorem pair_all {d : ℕ} {A A' : Finset (Fin n)} (hAA : Disjoint A A') (hA : A.card = d) (hA' : A'.card = d) (hn : 18432 ≤ n) (hd : 100 * d ≤ 35 * n)
    (Φ Ψ : Finset (Fin n) → ℝ) (hΦ : ∀ X, 0 ≤ Φ X ∧ Φ X ≤ 1) (hΨ : ∀ X, 0 ≤ Ψ X ∧ Ψ X ≤ 1) :
    (𝔼 σ : Equiv.Perm (Fin n), Φ (A.image σ) * Ψ (A'.image σ)) ^ 4 ≤ 16 * E d Φ ^ 3 * E d Ψ ^ 2 := by
  let m := 18432
  let dn : Finset (Fin (m + n)) → Finset (Fin n) := fun X => univ.filter fun x => Fin.natAdd m x ∈ X
  have ins : ∀ B : Finset (Fin n), B.map (up m n) ∩ Last.inside (m + n) m = ∅ := fun B => by
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro y hy hy'
    obtain ⟨x, -, rfl⟩ := mem_map.1 hy
    have := (mem_filter.1 hy').2
    change (Fin.natAdd m x).val < m at this; simp only [Fin.val_natAdd] at this; omega
  have key : ∀ (σ : Equiv.Perm (Fin (m + n))) (ρ : Equiv.Perm (Fin n)), (∀ x, σ (Fin.natAdd m x) = Fin.natAdd m (ρ x)) →
      ∀ B : Finset (Fin n), dn (σ • B.map (up m n)) = B.image ρ := fun σ ρ h B => by
    ext y
    simp only [dn, mem_filter, mem_univ, true_and, Last.smul_eq, mem_image, mem_map]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, e⟩
      change σ (Fin.natAdd m x) = _ at e
      rw [h] at e; exact ⟨x, hx, Fin.natAdd_injective n m e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, h x⟩
  have sd : ∀ B : Finset (Fin n), (B.map (up m n) \ Last.inside (m + n) m).card = B.card := fun B => by
    rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.2 (ins B)), card_map]
  have := Last.pair_bound (n := m + n) (m := m) (A := A.map (up m n)) (A' := A'.map (up m n)) ((disjoint_map _).2 hAA) le_rfl (by omega)
    (by rw [ins]; simp) (by rw [sd, hA]; omega) (by rw [ins]; simp) (by rw [sd, hA']; omega) (fun X => Φ (dn X)) (fun X => Ψ (dn X))
    (fun X => hΦ _) fun X => hΨ _
  rw [avg_lift _ (fun ρ => Φ (A.image ρ) * Ψ (A'.image ρ)) fun σ _ ρ h => by simp only [key σ ρ h],
    avg_lift _ (fun ρ => Φ (A.image ρ)) fun σ _ ρ h => by simp only [key σ ρ h],
    avg_lift _ (fun ρ => Ψ (A'.image ρ)) fun σ _ ρ h => by simp only [key σ ρ h], ex_image hA, ex_image hA'] at this
  exact this

end Locate
