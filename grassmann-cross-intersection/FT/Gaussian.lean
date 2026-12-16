module

public import FT.CountsFlags

@[expose] public section

/-!
## Gaussian coefficients and the size of a star

Define the coefficient by its geometric interpretation and derive the finite
product from the point–subspace incidence identity. The product is stated in
natural numbers with the denominators cleared.
-/

noncomputable section
open Module Finset
open scoped Classical

namespace FT

/-- The Gaussian coefficient counting the rank-`k` subspaces of `K^n`. -/
def gaussian (K : Type) [Field K] [Fintype K] (n k : ℕ) : ℕ :=
  Fintype.card (Gr K (Fin n → K) k)

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k n : ℕ}

lemma card_gr_gaussian (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (k : ℕ) :
    Fintype.card (Gr K V k) = gaussian K (finrank K V) k := by
  let e := LinearEquiv.ofFinrankEq V (Fin (finrank K V) → K) (R := K)
    (by rw [finrank_pi, Fintype.card_fin])
  unfold gaussian
  refine Fintype.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap e).toEquiv ?_)
  intro A
  change finrank K A = k ↔ finrank K (A.map e.toLinearMap) = k
  rw [e.finrank_map_eq]

lemma card_gr_complement (hn : k ≤ finrank K V) :
    Fintype.card (Gr K V k) = gaussian K (finrank K V) (finrank K V - k) := by
  rw [Fintype.card_congr (annGr hn), card_gr_gaussian, Subspace.dual_finrank_eq]

lemma card_star_gaussian (P : Gr K V 1) (hk : 0 < k) (hn : k ≤ finrank K V) :
    (star k P.val).card = gaussian K (finrank K V - 1) (k-1) := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq P.val
  rw [P.property] at he
  have hl : finrank K V - k ≤ finrank K P.val.dualAnnihilator := by omega
  rw [star_card_ann _ hn, inside_card, card_gr_complement hl,
    show finrank K P.val.dualAnnihilator = finrank K V - 1 by omega,
    show finrank K V - 1 - (finrank K V - k) = k - 1 by omega]

@[simp] lemma gaussian_zero (K : Type) [Field K] [Fintype K] (n : ℕ) :
    gaussian K n 0 = 1 := by
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨⊥, finrank_bot _ _⟩, fun A => Subtype.ext (Submodule.finrank_eq_zero.mp A.property)⟩

lemma gaussian_step (K : Type) [Field K] [Fintype K] (hk : 0 < k) (hn : k ≤ n) :
    gaussian K n k * (Fintype.card K ^ k - 1) =
      gaussian K (n-1) (k-1) * (Fintype.card K ^ n - 1) := by
  have hd : finrank K (Fin n → K) = n := by rw [finrank_pi, Fintype.card_fin]
  have hn' : k ≤ finrank K (Fin n → K) := hn.trans_eq hd.symm
  obtain ⟨P⟩ := gr_nonempty (hk.trans_le hn')
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hv : (0 : ℝ) < Fintype.card (Gr K (Fin n → K) k) :=
    by exact_mod_cast gr_card_pos hn'
  have h := dens_star P.val P.property hn'
  rw [dens, card_star_gaussian P hk hn', hd, div_eq_div_iff hv.ne'
    (qnum_pos hq (hk.trans_le hn)).ne', qnum, qnum, ← mul_div_assoc,
    div_mul_eq_mul_div, div_left_inj' (sub_pos.mpr hq).ne', mul_comm (_ ^ k - 1)] at h
  apply Nat.cast_injective (R := ℝ)
  have hp (m : ℕ) : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow m _ Fintype.card_pos
  simp only [Nat.cast_mul, Nat.cast_sub (hp _), Nat.cast_pow, Nat.cast_one]
  exact h.symm

/-- The standard product formula for a Gaussian coefficient, with no division. -/
theorem gaussian_product (K : Type) [Field K] [Fintype K] (hn : k ≤ n) :
    gaussian K n k * (∏ i ∈ range k, (Fintype.card K ^ (k-i) - 1)) =
      ∏ i ∈ range k, (Fintype.card K ^ (n-i) - 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prod_range_succ', prod_range_succ' (fun i => Fintype.card K ^ (n+1-i) - 1) k]
      simp only [Nat.succ_sub_succ, Nat.sub_zero]
      rw [mul_left_comm, gaussian_step K (Nat.succ_pos _) hn]
      simp only [Nat.succ_sub_one]
      rw [← mul_assoc, mul_comm _ (gaussian K n k), ih (Nat.le_of_succ_le_succ hn)]

end FT
