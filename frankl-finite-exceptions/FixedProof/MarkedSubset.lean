module

public import FixedProof.SliceDensity

@[expose] public section

open Finset LastTools

namespace Last.Signs

variable {α : Type*} [DecidableEq α] {I G : Finset α} {k : ℕ}

/-- In a uniform k-subset conditioned to contain x, removing x gives a
uniform (k−1)-subset of the side with x deleted. -/
theorem one_mark {x : α} (hx : x ∈ I) (hk₀ : 0 < k) (hk : k ≤ I.card)
    (f : Finset α → ℝ) :
    smean I k (fun A => if x ∈ A then f A else 0) =
      (k : ℝ) / I.card * smean (I.erase x) (k - 1) (fun A => f (insert x A)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have h : I = insert x (I.erase x) := (insert_erase hx).symm
  have fit : k ≤ (I.erase x).card := by rw [card_erase_of_mem hx]; omega
  nth_rw 1 [h]
  rw [smean_insert (notMem_erase x I) fit]
  have zero : smean (I.erase x) (k + 1) (fun A => if x ∈ A then f A else 0) = 0 := by
    refine expect_eq_zero fun A hA => ?_
    have hsub := (mem_powersetCard.mp hA).1
    exact ite_eq_right (fun hmem => notMem_erase _ _ (hsub hmem))
  rw [zero, mul_zero, zero_add]
  have cards : (#(I.erase x) : ℝ) + 1 = I.card := by
    exact_mod_cast (card_insert_of_notMem (notMem_erase x I)).symm.trans
      (congrArg card (insert_erase hx))
  simp only [Nat.add_one_sub_one, Nat.cast_succ, mem_insert, true_or, ite_true, cards]

/-- Conditional on the prescribed label, the law on the rest of the
designation is uniform. This identity mixes those laws over G. -/
theorem marked_subset (hG : G ⊆ I) (hG₀ : G.Nonempty) (hk₀ : 0 < k)
    (hk : k ≤ I.card) (f : Finset α → ℝ) :
    smean I k (fun A => labelDensity I G k A * f A) =
      (G.card : ℝ)⁻¹ * ∑ x ∈ G, smean (I.erase x) (k - 1) (fun A => f (insert x A)) := by
  let q := (k : ℝ) / I.card
  have q₀ : 0 < q := by
    have I₀ : 0 < I.card := hk₀.trans_le hk
    unfold q
    positivity
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  have e (A : Finset α) : labelDensity I G k A * f A =
      (q * G.card)⁻¹ * ∑ x ∈ G, if x ∈ A then f A else 0 := by
    rw [labelDensity, hits, div_eq_inv_mul, mul_assoc, ← sum_filter, inter_comm G A]
    have eq : G.filter (· ∈ A) = A ∩ G := by ext x; simp [and_comm]
    rw [eq, sum_const, nsmul_eq_mul]
  simp_rw [e, smean_mul_left, smean_sum]
  rw [sum_congr rfl (fun x hx => one_mark (hG hx) hk₀ hk f), ← mul_sum]
  change _ = _
  simp only [← mul_assoc]
  congr 1
  field_simp [q₀.ne', G₀.ne']
  rfl

end Last.Signs
