module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
public import FixedProof.Locate.Perms
public import Joined.LastTools.Esymm

@[expose] public section

/-!
# Weights on placed labels

A uniform permutation of a finite set places two disjoint sets of positions `K₁`, `K₂`. Upper and lower bounds of the mean of
`∏_{K₁} f ∏_{K₂} g`, `f, g ≥ 0`.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {A : Type*} [Fintype A] [DecidableEq A]

lemma exists_perm_colour {κ : Type*} [DecidableEq κ] (c c' : A → κ)
    (h : ∀ i, (univ.filter fun x => c x = i).card = (univ.filter fun x => c' x = i).card) : ∃ π : Equiv.Perm A, ∀ x, c' (π x) = c x := by
  have e : ∀ i, Nonempty ({x // c x = i} ≃ {x // c' x = i}) := fun i =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h i)⟩
  replace e := fun i => (e i).some
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv c')), fun x => ?_⟩
  exact (e (c x) ⟨x, rfl⟩).2

/-- pairs of disjoint sets of given sizes -/
def pairs (A : Type*) [Fintype A] [DecidableEq A] (k l : ℕ) : Finset (Σ _ : Finset A, Finset A) :=
  (powersetCard k univ).sigma fun S => powersetCard l Sᶜ

lemma mem_pairs {k l : ℕ} {p : Σ _ : Finset A, Finset A} : p ∈ pairs A k l ↔ p.1.card = k ∧ Disjoint p.1 p.2 ∧ p.2.card = l := by
  unfold pairs
  rw [mem_sigma, mem_powersetCard, mem_powersetCard, subset_compl_iff_disjoint_left]; simp

lemma card_pairs (k l : ℕ) : (pairs A k l).card = (Fintype.card A).choose k * (Fintype.card A - k).choose l := by
  unfold pairs
  rw [card_sigma, sum_congr rfl fun S hS => by rw [card_powersetCard, card_compl, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- two disjoint sets are placed uniformly -/
lemma place {K₁ K₂ : Finset A} (hK : Disjoint K₁ K₂) (F : Finset A → Finset A → ℝ) :
    𝔼 π : Equiv.Perm A, F (K₁.image π) (K₂.image π) = 𝔼 p ∈ pairs A K₁.card K₂.card, F p.1 p.2 := by
  let col : Finset A → Finset A → A → Fin 3 := fun S T x => if x ∈ S then 0 else if x ∈ T then 1 else 2
  have f0 : ∀ S T : Finset A, (univ.filter fun x => col S T x = 0) = S := fun S T => by
    ext x; simp only [col, mem_filter, mem_univ, true_and]; split
    · simp_all
    · split <;> simp_all
  have f1 : ∀ S T : Finset A, Disjoint S T → (univ.filter fun x => col S T x = 1) = T := fun S T h => by
    ext x; simp only [col, mem_filter, mem_univ, true_and]; split
    · rename_i hx; simp [disjoint_left.1 h hx]
    · split <;> simp_all
  have f2 : ∀ S T : Finset A, (univ.filter fun x => col S T x = 2) = (S ∪ T)ᶜ := fun S T => by
    ext x; simp only [col, mem_filter, mem_univ, true_and, mem_compl, mem_union]; split
    · simp_all
    · split <;> simp_all
  have mv : ∀ p ∈ pairs A K₁.card K₂.card, ∃ τ : Equiv.Perm A, K₁.image τ = p.1 ∧ K₂.image τ = p.2 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
    obtain ⟨τ, hτ⟩ := exists_perm_colour (col K₁ K₂) (col p.1 p.2) (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, f0]; exact h1.symm
      · simp only [Fin.mk_one, f1 _ _ hK, f1 _ _ h2]; exact h3.symm
      · change (univ.filter fun x => col K₁ K₂ x = 2).card = (univ.filter fun x => col p.1 p.2 x = 2).card
        rw [f2, f2, card_compl, card_compl, card_union_of_disjoint hK, card_union_of_disjoint h2, h1, h3])
    have im : ∀ (B B' : Finset A), (∀ x, τ x ∈ B' ↔ x ∈ B) → B.image τ = B' := fun B B' h => by
      ext y; obtain ⟨x, rfl⟩ := τ.surjective y
      rw [h, mem_image]; exact ⟨fun ⟨z, hz, e⟩ => τ.injective e ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
    refine ⟨τ, im _ _ fun x => ?_, im _ _ fun x => ?_⟩
    · have := hτ x
      rw [← f0 p.1 p.2, ← f0 K₁ K₂]; simp only [mem_filter, mem_univ, true_and]; rw [this]
    · have := hτ x
      have e1 : τ x ∈ p.2 ↔ col p.1 p.2 (τ x) = 1 := by rw [← mem_filter_univ (p := fun y => col p.1 p.2 y = 1), f1 _ _ h2]
      have e2 : x ∈ K₂ ↔ col K₁ K₂ x = 1 := by rw [← mem_filter_univ (p := fun y => col K₁ K₂ y = 1), f1 _ _ hK]
      rw [e1, e2, this]
  have ne : (pairs A K₁.card K₂.card).Nonempty := ⟨⟨K₁, K₂⟩, mem_pairs.2 ⟨rfl, hK, rfl⟩⟩
  have c1 : 𝔼 π : Equiv.Perm A, F (K₁.image π) (K₂.image π) = 𝔼 p ∈ pairs A K₁.card K₂.card, 𝔼 π : Equiv.Perm A, F (p.1.image π) (p.2.image π) := by
    symm
    rw [← expect_const ne (𝔼 π : Equiv.Perm A, F (K₁.image π) (K₂.image π))]
    refine expect_congr rfl fun p hp => ?_
    obtain ⟨τ, h1, h2⟩ := mv p hp
    rw [← h1, ← h2]
    refine Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    simp only [image_image]; rfl
  rw [c1, expect_comm]
  have c2 : ∀ π : Equiv.Perm A, 𝔼 p ∈ pairs A K₁.card K₂.card, F (p.1.image π) (p.2.image π) = 𝔼 p ∈ pairs A K₁.card K₂.card, F p.1 p.2 := fun π => by
    refine expect_bij' (fun p _ => ⟨p.1.image π, p.2.image π⟩) (fun p _ => ⟨p.1.image π.symm, p.2.image π.symm⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
      exact mem_pairs.2 ⟨by rw [card_image_of_injective _ π.injective, h1], (disjoint_image π.injective).2 h2, by rw [card_image_of_injective _ π.injective, h3]⟩
    · intro p hp; obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
      exact mem_pairs.2 ⟨by rw [card_image_of_injective _ π.symm.injective, h1], (disjoint_image π.symm.injective).2 h2,
        by rw [card_image_of_injective _ π.symm.injective, h3]⟩
    · intro p _; simp [image_image]
    · intro p _; simp [image_image]
    · intro p _; rfl
  rw [expect_congr rfl fun π _ => c2 π]; exact Fintype.expect_const _

/-- the mean as a quotient of symmetric functions -/
lemma place_prod {K₁ K₂ : Finset A} (hK : Disjoint K₁ K₂) (f g : A → ℝ) :
    𝔼 π : Equiv.Perm A, (∏ x ∈ K₁, f (π x)) * ∏ x ∈ K₂, g (π x) =
      (∑ S ∈ powersetCard K₁.card univ, (∏ x ∈ S, f x) * es Sᶜ g K₂.card) /
        ((Fintype.card A).choose K₁.card * (Fintype.card A - K₁.card).choose K₂.card : ℕ) := by
  have := place hK fun S T => (∏ x ∈ S, f x) * ∏ x ∈ T, g x
  have e : ∀ π : Equiv.Perm A, (∏ x ∈ K₁.image π, f x) * ∏ x ∈ K₂.image π, g x = (∏ x ∈ K₁, f (π x)) * ∏ x ∈ K₂, g (π x) := fun π => by
    rw [prod_image π.injective.injOn, prod_image π.injective.injOn]
  simp only [e] at this
  rw [this, expect_eq_sum_div_card, card_pairs]
  congr 1
  unfold pairs es
  rw [sum_sigma]; exact sum_congr rfl fun S _ => by rw [mul_sum]

/-- **(L1)** upper bound -/
theorem place_le {K₁ K₂ : Finset A} (hK : Disjoint K₁ K₂) (hN : K₁.card < Fintype.card A) {f g : A → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    𝔼 π : Equiv.Perm A, (∏ x ∈ K₁, f (π x)) * ∏ x ∈ K₂, g (π x) ≤
      ((∑ x, f x) / Fintype.card A) ^ K₁.card * ((∑ x, g x) / (Fintype.card A - K₁.card)) ^ K₂.card := by
  rw [place_prod hK]
  set N := Fintype.card A with hNd
  have hle : K₁.card + K₂.card ≤ N := by rw [← card_union_of_disjoint hK]; exact card_le_univ _
  have p1 : (0 : ℝ) < N.choose K₁.card := by exact_mod_cast Nat.choose_pos hN.le
  have p2 : (0 : ℝ) < (N - K₁.card).choose K₂.card := by exact_mod_cast Nat.choose_pos (by omega)
  have cN : ((N - K₁.card : ℕ) : ℝ) = N - K₁.card := by push_cast [hN.le]; ring
  have N1 : (0 : ℝ) < N - K₁.card := by rw [← cN]; exact_mod_cast (by omega : 0 < N - K₁.card)
  push_cast
  rw [div_le_iff₀ (mul_pos p1 p2)]
  have h1 : ∀ S ∈ powersetCard K₁.card (univ : Finset A), es Sᶜ g K₂.card ≤ (N - K₁.card).choose K₂.card * ((∑ x, g x) / (N - K₁.card)) ^ K₂.card := fun S hS => by
    refine (es_le_choose (fun x _ => hg x) _).trans ?_
    rw [card_compl, (mem_powersetCard.1 hS).2, ← hNd, cN]
    have : ∑ x ∈ Sᶜ, g x ≤ ∑ x, g x := sum_le_univ_sum_of_nonneg hg
    have h0 : 0 ≤ ∑ x ∈ Sᶜ, g x := sum_nonneg fun x _ => hg x
    gcongr
  have g0 : 0 ≤ ((∑ x, g x) / ((N : ℝ) - K₁.card)) ^ K₂.card := pow_nonneg (div_nonneg (sum_nonneg fun x _ => hg x) N1.le) _
  calc _ ≤ ∑ S ∈ powersetCard K₁.card univ, (∏ x ∈ S, f x) * ((N - K₁.card).choose K₂.card * ((∑ x, g x) / (N - K₁.card)) ^ K₂.card) :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h1 S hS) (prod_nonneg fun x _ => hf x)
    _ = es univ f K₁.card * ((N - K₁.card).choose K₂.card * ((∑ x, g x) / (N - K₁.card)) ^ K₂.card) := by unfold es; rw [sum_mul]
    _ ≤ (N.choose K₁.card * ((∑ x, f x) / N) ^ K₁.card) * ((N - K₁.card).choose K₂.card * ((∑ x, g x) / (N - K₁.card)) ^ K₂.card) := by
        have := es_le_choose (M := (univ : Finset A)) (fun x _ => hf x) K₁.card
        rw [card_univ] at this
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

end Locate
