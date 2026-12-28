module

public import FixedProof.Scores.CompB
public import FixedProof.Last.RowSplitB
public import FixedProof.Scores.SmoothB

@[expose] public section

/-!
# The disjoint mean on functions without affine part

`dis2` multiplies the part of level `(i, l)` by a scalar of modulus at most `ρ^(i + l)`. So it contracts functions orthogonal to the affine
functions by `ρ²`. Affine functions are handled directly.
-/

open Finset
open scoped BigOperators Classical

namespace Last.Lev

variable {n A A' : ℕ} {I I' : Finset (Fin n)}

/-- the contraction, for sums over all pairs of sets -/
theorem bil_contr {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h : A + A ≤ I.card) (h' : A' + A' ≤ I'.card) (hc : ∀ j, cf I.card A A j ≤ ρ ^ j)
    (hc' : ∀ j, cf I'.card A' A' j ≤ ρ ^ j) (F : Fn I I' A A') (hF : ∀ G : Fn I I' A A', Aff G → bil F G = 0) :
    bil (DD I I' A A' F) (DD I I' A A' F) ≤ (ρ ^ 2) ^ 2 * bil F F := by
  set S := range (A + 1) ×ˢ range (A' + 1)
  let w : ℕ × ℕ → ℝ := fun p => ((-1) ^ p.1 * cf I.card A A p.1) * ((-1) ^ p.2 * cf I'.card A' A' p.2)
  have e1 : DD I I' A A' F = ∑ p ∈ S, w p • comp p.1 p.2 F := by
    conv_lhs => rw [← comp_sum F, map_sum]
    exact sum_congr rfl fun p _ => DD_comp h h' F p.1 p.2
  have e2 : bil F F = ∑ p ∈ S, bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
    have := bil_part F S
    rwa [comp_sum] at this
  have e3 : ∀ p ∈ S, bil (comp p.1 p.2 F) (∑ q ∈ S, w q • comp q.1 q.2 F) = w p * bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
    intro p hp
    rw [bil_comm, bil_sum, sum_eq_single p]
    · rw [bil_smul]
    · intro q _ hq
      rw [bil_smul, comp_orth (fun e => hq (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))), mul_zero]
    · exact fun hq => absurd hp hq
  have e4 : bil (DD I I' A A' F) (DD I I' A A' F) = ∑ p ∈ S, w p ^ 2 * bil (comp p.1 p.2 F) (comp p.1 p.2 F) := by
    rw [e1, bil_sum]
    exact sum_congr rfl fun p hp => by rw [bil_smul, e3 p hp]; ring
  rw [e4, e2, mul_sum]
  refine sum_le_sum fun p hp => ?_
  by_cases h2 : p.1 + p.2 < 2
  · have z := hF _ (comp_aff h2 F)
    have k := bil_comp F {p} (fun _ => 1) (singleton_subset_iff.2 hp)
    simp only [sum_singleton, one_smul, one_mul] at k
    rw [← k, z, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (bil_self _)
    have c1 := cf_nonneg I.card A A p.1
    have c2 := cf_nonneg I'.card A' A' p.2
    have : |w p| ≤ ρ ^ 2 := by
      simp only [w, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg c1, abs_of_nonneg c2]
      calc _ ≤ ρ ^ p.1 * ρ ^ p.2 := mul_le_mul (hc _) (hc' _) c2 (by positivity)
        _ = ρ ^ (p.1 + p.2) := (pow_add _ _ _).symm
        _ ≤ ρ ^ 2 := pow_le_pow_of_le_one h0 h1 (by omega)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

end Last.Lev

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {B κ e : ℤ} {p₁ : ℝ}

/-- an affine function of a row -/
def aff {α : Type*} (a : ℝ) (c c' : α → ℝ) (X Y : Finset α) : ℝ := a + ∑ x ∈ X, c x + ∑ y ∈ Y, c' y

theorem E2_bil (φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ) (P : Finset (Fin U.card)) (Q : Finset (Fin V.card)) :
    E2 U V (fun w w' => φ (w.im P) (w'.im Q) * ψ (w.im P) (w'.im Q)) =
      Lev.bil (fun (X : powersetCard P.card U) (Y : powersetCard Q.card V) => φ X.1 Y.1) (fun X Y => ψ X.1 Y.1) /
        ((U.card.choose P.card : ℝ) * V.card.choose Q.card) := by
  rw [E2_pc P Q fun X Y => φ X Y * ψ X Y]
  unfold Lev.bil
  simp only [expect_eq_sum_div_card, card_powersetCard]
  rw [← sum_div, div_div, mul_comm (V.card.choose Q.card : ℝ), ← sum_coe_sort (powersetCard P.card U)]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_coe_sort (powersetCard Q.card V)]

theorem contr {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {P : Finset (Fin U.card)} {Q : Finset (Fin V.card)} (h : P.card + P.card ≤ U.card)
    (h' : Q.card + Q.card ≤ V.card) (hc : ∀ j, Lev.cf U.card P.card P.card j ≤ ρ ^ j) (hc' : ∀ j, Lev.cf V.card Q.card Q.card j ≤ ρ ^ j)
    (F : Finset (Fin n) → Finset (Fin n) → ℝ) (hF : ∀ a c c', E2 U V (fun w w' => F (w.im P) (w'.im Q) * aff a c c' (w.im P) (w'.im Q)) = 0) :
    n2 U V (fun w w' => dis2 U V P.card Q.card F (w.im P) (w'.im Q)) ≤ ρ ^ 2 * n2 U V fun w w' => F (w.im P) (w'.im Q) := by
  have pos : (0 : ℝ) < (U.card.choose P.card : ℝ) * V.card.choose Q.card := by
    have := Nat.choose_pos (show P.card ≤ U.card by omega)
    have := Nat.choose_pos (show Q.card ≤ V.card by omega)
    positivity
  have key := Lev.bil_contr h0 h1 h h' hc hc' (fun X Y => F X.1 Y.1) (by
    rintro G ⟨a, c, c', hG⟩
    have := hF a c c'
    rw [E2_bil F (aff a c c'), div_eq_zero_iff, or_iff_left pos.ne'] at this
    rw [← this]
    congr 1; funext X Y; exact hG X Y)
  have e : ∀ φ : Finset (Fin n) → Finset (Fin n) → ℝ, n2 U V (fun w w' => φ (w.im P) (w'.im Q)) ^ 2 =
      Lev.bil (fun (X : powersetCard P.card U) (Y : powersetCard Q.card V) => φ X.1 Y.1) (fun X Y => φ X.1 Y.1) / ((U.card.choose P.card : ℝ) * V.card.choose Q.card) := by
    intro φ; rw [n2_sq, ← E2_bil φ φ]; congr 1; funext w w'; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (n2_nonneg _))
  rw [mul_pow, e (dis2 U V P.card Q.card F), e F, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) key) pos.le
  congr 1 <;> · funext X Y; exact (DD_val F X Y).symm

/-- the disjoint mean of a linear function -/
theorem dis_lin {α : Type*} [DecidableEq α] {U X : Finset α} (hX : X ⊆ U) {q : ℕ} (hq : q ≤ (U \ X).card) {c : α → ℝ} (hc : ∑ x ∈ U, c x = 0) :
    𝔼 A ∈ powersetCard q (U \ X), ∑ x ∈ A, c x = -((q : ℝ) / (U \ X).card * ∑ x ∈ X, c x) := by
  have := LastTools.smean_linear hq c
  unfold LastTools.smean at this
  rw [this, expect_sub_sum hX c hc]; ring

end Last
