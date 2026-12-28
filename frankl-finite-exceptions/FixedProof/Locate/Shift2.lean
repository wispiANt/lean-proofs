module

public import FixedProof.Locate.Shift
public import FixedProof.Locate.Perms
public import FixedProof.Locate.Averages

@[expose] public section

/-!
# The shifts of the rows in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- sampling without replacement -/
lemma sample_sq {A : Type*} [Fintype A] [DecidableEq A] (h2 : 2 ≤ Fintype.card A) (K : Finset A) (v : A → ℝ) :
    𝔼 π : Equiv.Perm A, (∑ x ∈ K, v (π x)) ^ 2 ≤ (∑ x, v x) ^ 2 + ∑ x, v x ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card A := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K.card := ⟨_, rfl⟩
  have kN : k ≤ N := by rw [hk, hN]; exact_mod_cast card_le_univ K
  have k0 : 0 ≤ k := by rw [hk]; exact Nat.cast_nonneg _
  obtain ⟨S₁, hS₁⟩ : ∃ S, S = ∑ x, v x := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S, S = ∑ x, v x ^ 2 := ⟨_, rfl⟩
  have S20 : 0 ≤ S₂ := by rw [hS₂]; exact sum_nonneg fun _ _ => sq_nonneg _
  let F : A → A → ℝ := fun a b => if a = b then 0 else v a * v b
  have off : ∀ x y : A, x ≠ y → 𝔼 π : Equiv.Perm A, v (π x) * v (π y) = (S₁ ^ 2 - S₂) / (N * (N - 1)) := fun x y hxy => by
    have := ex_two h2 hxy F fun a => by simp [F]
    have e : ∀ π : Equiv.Perm A, F (π x) (π y) = v (π x) * v (π y) := fun π => by
      simp only [F]; rw [if_neg fun h => hxy (π.injective h)]
    simp only [e] at this
    rw [this, ← hN]; congr 1
    have : ∀ a, ∑ b, F a b = v a * S₁ - v a ^ 2 := fun a => by
      rw [hS₁, mul_sum, ← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ (mem_univ a)]
      simp only [F, if_pos rfl]
      rw [sum_congr rfl fun b hb => if_neg (ne_of_mem_erase hb).symm]; ring
    simp only [this, sum_sub_distrib, ← sum_mul, ← hS₁, ← hS₂]; ring
  have dia : ∀ x : A, 𝔼 π : Equiv.Perm A, v (π x) * v (π x) = S₂ / N := fun x => by
    rw [ex_one_label x fun a => v a * v a, expect_eq_sum_div_card, card_univ, ← hN, hS₂]; simp only [sq]
  have ex : 𝔼 π : Equiv.Perm A, (∑ x ∈ K, v (π x)) ^ 2 = k * (S₂ / N) + k * (k - 1) * ((S₁ ^ 2 - S₂) / (N * (N - 1))) := by
    simp only [sq, sum_mul_sum, expect_sum_comm]
    have : ∀ x ∈ K, ∑ y ∈ K, 𝔼 π : Equiv.Perm A, v (π x) * v (π y) = S₂ / N + (k - 1) * ((S₁ ^ 2 - S₂) / (N * (N - 1))) := fun x hx => by
      rw [← add_sum_erase _ _ hx, dia, sum_congr rfl fun y hy => off x y (ne_of_mem_erase hy).symm, sum_const, card_erase_of_mem hx, nsmul_eq_mul]
      rw [hk]; push_cast [Nat.one_le_iff_ne_zero.2 (card_ne_zero_of_mem hx)]; ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← hk]; ring
  rw [ex, ← hS₁, ← hS₂]
  have N1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have t1 : k * (S₂ / N) ≤ S₂ := by rw [mul_div_assoc', div_le_iff₀ N0]; nlinarith
  rcases le_total S₂ (S₁ ^ 2) with hs | hs
  · have t2 : k * (k - 1) * ((S₁ ^ 2 - S₂) / (N * (N - 1))) ≤ S₁ ^ 2 - S₂ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : k * (k - 1) ≤ N * (N - 1) := by nlinarith
      nlinarith
    linarith
  · have t2 : k * (k - 1) * ((S₁ ^ 2 - S₂) / (N * (N - 1))) ≤ 0 := by
      rcases le_or_gt 1 k with h1 | h1
      · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      · have : k = 0 := by
          rw [hk] at h1 ⊢; have : K.card < 1 := by exact_mod_cast h1
          have : K.card = 0 := by omega
          rw [this]; simp
        rw [this]; simp
    nlinarith [sq_nonneg S₁]

variable {n h g : ℕ}

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

/-- a part of the repeats -/
theorem tw_part (W : Wt n h g f w A z) {H P : Finset (Fin n)} (hHP : Disjoint H P) (cP : P.card = g) {K : Finset (Fin n)} (hK : K ⊆ P) (c : Fin n → ℝ) :
    𝔼 σ, tw H P f w σ * (∑ x ∈ K, c (σ x)) ^ 2 ≤ 𝔼 σ, tw H P f w σ * ((∑ x ∈ P, c (σ x)) ^ 2 + ∑ x ∈ P, c (σ x) ^ 2) := by
  let B := {x // x ∈ P}
  let ex : Equiv.Perm B → Equiv.Perm (Fin n) := fun π => Equiv.Perm.ofSubtype π
  have inv : ∀ π σ, tw H P f w (σ * ex π) = tw H P f w σ := fun π σ => by
    unfold tw
    congr 1
    · exact prod_congr rfl fun x hx => by
        simp only [ex, Equiv.Perm.mul_apply]; rw [Equiv.Perm.ofSubtype_apply_of_not_mem π (disjoint_left.1 hHP hx)]
    · simp only [Equiv.Perm.mul_apply]
      exact Equiv.Perm.prod_comp (ex π) P (fun y => w (σ y)) fun x hx => by
        by_contra hc; exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem π hc)
  have av : ∀ Ψ : Equiv.Perm (Fin n) → ℝ, 𝔼 σ, tw H P f w σ * Ψ σ = 𝔼 σ, tw H P f w σ * 𝔼 π, Ψ (σ * ex π) := fun Ψ => by
    have e1 : ∀ π, 𝔼 σ, tw H P f w σ * Ψ σ = 𝔼 σ, tw H P f w σ * Ψ (σ * ex π) := fun π => by
      refine (Fintype.expect_equiv (Equiv.mulRight (ex π)) _ _ fun σ => ?_).symm
      rw [Equiv.coe_mulRight, inv]
    rw [← Fintype.expect_const (ι := Equiv.Perm B) (𝔼 σ, tw H P f w σ * Ψ σ), expect_congr rfl fun π _ => e1 π, expect_comm]
    exact expect_congr rfl fun σ _ => by rw [← ex_mul]
  rw [av]
  refine ex_mono fun σ => mul_le_mul_of_nonneg_left ?_ (tw_nonneg W.f0 W.w0 σ)
  have e : ∀ π : Equiv.Perm B, ∑ x ∈ K, c ((σ * ex π) x) = ∑ x ∈ K.subtype (· ∈ P), c (σ (π x)) := fun π => by
    rw [← sum_subtype_of_mem (p := (· ∈ P)) (fun x => c ((σ * ex π) x)) fun x hx => hK hx]
    exact sum_congr rfl fun x _ => by simp only [ex, Equiv.Perm.mul_apply]; rw [Equiv.Perm.ofSubtype_apply_coe]
  simp only [e]
  have c2 : 2 ≤ Fintype.card B := by rw [Fintype.card_coe, cP]; exact W.g2
  refine (sample_sq c2 _ fun y : B => c (σ y)).trans (le_of_eq ?_)
  rw [sum_coe_sort P fun y => c (σ y), sum_coe_sort P fun y => c (σ y) ^ 2]

end Wt

end Locate
