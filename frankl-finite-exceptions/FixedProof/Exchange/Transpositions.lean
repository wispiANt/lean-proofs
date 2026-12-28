module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Joined.Last.LevelsB
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Algebra.Group.End
public import FixedProof.Scores.MaxC
public import Joined.Last.LevelsD
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

/-! Uniform ordered choices of two labels, and their relation to the
uniform transpositions used in the energy estimate. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω] [Nonempty Ω]

noncomputable def distinctSwaps (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) :=
  univ.filter Equiv.Perm.IsSwap

private theorem swap_fibre (a b : α) (hab : a ≠ b) :
    ({p : α × α | p.1 ≠ p.2} : Finset (α × α)).filter
      (fun p => Equiv.swap p.1 p.2 = Equiv.swap a b) = {(a, b), (b, a)} := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, he⟩
    have e : ({x, y} : Finset α) = {a, b} := by
      rw [← Equiv.Perm.support_swap hne, ← Equiv.Perm.support_swap hab, he]
    have hx : x = a ∨ x = b := by simpa only [e, mem_insert, mem_singleton] using
      (mem_insert_self x ({y} : Finset α))
    have hy : y = a ∨ y = b := by simpa only [e, mem_insert, mem_singleton] using
      (mem_insert_of_mem (mem_singleton_self y) : y ∈ ({x, y} : Finset α))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab, rfl⟩
    · exact ⟨hab.symm, Equiv.swap_comm _ _⟩

theorem expect_ordered_swaps (f : Equiv.Perm α → ℝ) (h₁ : f 1 = 0) :
    let U : Finset (α × α) := univ.filter fun p => p.1 ≠ p.2
    (𝔼 x : α, 𝔼 y : α, f (Equiv.swap x y)) =
      ((U.card : ℝ) / (Fintype.card α : ℝ) ^ 2) * (𝔼 s ∈ distinctSwaps α, f s) := by
  let U : Finset (α × α) := univ.filter fun p => p.1 ≠ p.2
  have e : (𝔼 p ∈ U, f (Equiv.swap p.1 p.2)) = 𝔼 s ∈ distinctSwaps α, f s := by
    apply Last.Lev.expect_fiber (q := 2) (fun p : α × α => Equiv.swap p.1 p.2)
    · intro p hp
      exact mem_filter.2 ⟨mem_univ _, ⟨p.1, p.2, (mem_filter.1 hp).2, rfl⟩⟩
    · norm_num
    · intro σ hσ
      obtain ⟨a, b, hab, rfl⟩ := (mem_filter.1 hσ).2
      rw [swap_fibre a b hab, card_insert_of_notMem]
      · simp
      · simp [hab]
  have hsum : (∑ p : α × α, f (Equiv.swap p.1 p.2)) = ∑ p ∈ U, f (Equiv.swap p.1 p.2) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · simp only [not_not] at hp
      rw [hp, Equiv.swap_self]
      exact h₁
  have hproduct : (𝔼 x : α, 𝔼 y : α, f (Equiv.swap x y)) =
      𝔼 p : α × α, f (Equiv.swap p.1 p.2) := by
    rw [← univ_product_univ, expect_product]
  rw [hproduct, Fintype.expect_eq_sum_div_card, hsum, Fintype.card_prod, Nat.cast_mul, ← sq, ← e,
    expect_eq_sum_div_card]
  by_cases hc : U.card = 0
  · simp [card_eq_zero.1 hc]
  · have hc' : (U.card : ℝ) ≠ 0 := by exact_mod_cast hc
    field_simp
    rfl

/-- Lift label permutations faithfully to permutations of the sample space. -/
def mulLeftHom (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := Equiv.ext fun _ => one_mul _
  map_mul' _ _ := Equiv.ext fun _ => mul_assoc _ _ _

theorem mulLeftHom_inj {G : Type*} [Group G] : Function.Injective (mulLeftHom G) := by
  intro x y h
  have he := DFunLike.congr_fun h (1 : G)
  change x * 1 = y * 1 at he
  simpa only [mul_one] using he

variable (η : Equiv.Perm α →* Equiv.Perm Ω)

noncomputable def swapDir (g : Ω → ℝ) (w : Ω) : ℝ :=
  𝔼 x : α, 𝔼 y : α, (g w - g (η (Equiv.swap x y) w))

noncomputable def swapGam (g : Ω → ℝ) (w : Ω) : ℝ :=
  𝔼 x : α, 𝔼 y : α, (g (η (Equiv.swap x y) w) - g w) ^ 2

theorem swap_energy (hi : Function.Injective η) {g : Ω → ℝ} {B : ℝ}
    (hg : ∀ w, |g w| ≤ B) (hne : (distinctSwaps α).Nonempty) :
    EE (fun w => swapGam η g w ^ 2) ≤ 36 * B ^ 2 * EE (fun w => swapDir η g w ^ 2) := by
  let S := (distinctSwaps α).image η
  have inv : Invo S := by
    refine ⟨hne.image _, ?_, ?_⟩
    ·
      intro s hs w
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
      obtain ⟨a, b, _, rfl⟩ := (mem_filter.1 hu).2
      change (η (Equiv.swap a b) * η (Equiv.swap a b)) w = _
      rw [← map_mul, Equiv.swap_mul_self, map_one]
      rfl
    ·
      intro s hs t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
      obtain ⟨a, b, hab, rfl⟩ := (mem_filter.1 hu).2
      obtain ⟨x, y, hxy, rfl⟩ := (mem_filter.1 hv).2
      have e := Equiv.mul_swap_eq_swap_mul (Equiv.swap x y) a b
      rw [← map_mul, ← map_mul, e, mul_assoc, Equiv.swap_mul_self, mul_one]
      exact mem_image_of_mem η (mem_filter.2 ⟨mem_univ _, ⟨_, _, (Equiv.swap x y).injective.ne hab, rfl⟩⟩)
  let c : ℝ := ((univ.filter (fun p : α × α => p.1 ≠ p.2)).card : ℝ) / (Fintype.card α : ℝ) ^ 2
  have gd (w : Ω) : swapDir η g w = c * Dir S g w := by
    rw [swapDir]
    refine (expect_ordered_swaps (fun s => g w - g (η s w)) (by simp)).trans ?_
    congr 1
    exact (expect_image hi.injOn (f := fun s => g w - g (s w))).symm
  have gg (w : Ω) : swapGam η g w = c * Gam S g w := by
    rw [swapGam]
    refine (expect_ordered_swaps (fun s => (g (η s w) - g w) ^ 2) (by simp)).trans ?_
    congr 1
    exact (expect_image hi.injOn (f := fun s => (g (s w) - g w) ^ 2)).symm
  simp_rw [gd, gg, mul_pow]
  rw [EE_mul, EE_mul]
  rw [show 36 * B ^ 2 * (c ^ 2 * EE (fun w => Dir S g w ^ 2)) =
    c ^ 2 * (36 * B ^ 2 * EE (fun w => Dir S g w ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (gam_le inv hg) (sq_nonneg c)

end Exchange
