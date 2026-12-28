module

public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Exact moments of the conditional slice score on its available
population, including the mean correction caused by excluding labels. -/
theorem conditional_slice_score_moments (A : Finset α) (k : ℕ) (hk : k ≤ A.card)
    (c : α → ℝ) :
    let m := (∑ x ∈ A, c x)/A.card
    smean A k (fun X => ∑ x ∈ X, c x) = (k : ℝ)*m ∧
    smean A k (fun X => ((∑ x ∈ X, c x)-(k : ℝ)*m)^2) =
      ((k : ℝ)*(A.card-k)/(A.card*(A.card-1))) *
        ((∑ x ∈ A, (c x)^2) - (A.card : ℝ)*m^2) := by
  intro m
  have hm := smean_linear (M := A) hk c
  refine ⟨hm.trans (by dsimp [m]; ring),?_⟩
  let b x := c x-m
  have hcenter : ∑ x ∈ A, b x = 0 := by
    simp only [b,sum_sub_distrib,sum_const,nsmul_eq_mul]
    by_cases hA : A.card = 0
    · simp [card_eq_zero.mp hA]
    · dsimp [m]
      rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hA),sub_self]
  have hscore (X : Finset α) (hX : X.card = k) :
      (∑ x ∈ X, c x)-(k : ℝ)*m = ∑ x ∈ X, b x := by
    simp only [b,sum_sub_distrib,sum_const,nsmul_eq_mul,hX]
  have hSq : (∑ x ∈ A, b x^2) = (∑ x ∈ A, (c x)^2) - (A.card : ℝ)*m^2 := by
    have hz : (∑ x ∈ A, c x) = (A.card : ℝ)*m := by
      have h := hcenter
      simp only [b,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
      linarith
    simp only [b,sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,hz]
    ring
  have hV := smean_mul hk hcenter b
  simp only [← sq] at hV
  rw [smean_congr (fun X _ hX => by rw [hscore X hX]), hV, hSq]

omit [DecidableEq α] in
/-- The random square sum in the conditional variance has squared
L² fluctuation bounded by the sampling fraction times the fourth
label moment. This keeps the sharper third-moment scale after using
a bound on individual coefficients. -/
theorem conditional_square_sum_fluctuation (A : Finset α) (k : ℕ)
    (hk : k ≤ A.card) (c : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hC : ∀ x ∈ A, |c x| ≤ M) :
    let T := ∑ x ∈ A, (c x)^2
    smean A k (fun X => ((∑ x ∈ X, (c x)^2) - (k : ℝ)/A.card*T)^2) ≤
      ((k : ℝ)/A.card)*M*(∑ x ∈ A, |c x|^3) := by
  classical
  intro T
  obtain ⟨_,h⟩ := conditional_slice_score_moments A k hk (fun x => (c x)^2)
  rw [show (k : ℝ)/A.card*T = (k : ℝ)*(T/A.card) by ring, h]
  by_cases hk0 : k = 0
  · subst k; simp
  have hk' : 0 < k := Nat.pos_of_ne_zero hk0
  have hm : (0 : ℝ) < A.card := by exact_mod_cast (hk'.trans_le hk)
  have hkr : (k : ℝ) ≤ A.card := by exact_mod_cast hk
  have hK₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  let γ := (k : ℝ)*(A.card-k)/(A.card*(A.card-1))
  have hγ₀ : 0 ≤ γ := by
    dsimp [γ]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkr))
      (mul_nonneg hm.le (sub_nonneg.mpr (hK₁.trans hkr)))
  have hγ : γ ≤ (k : ℝ)/A.card := by
    rw [show γ = (k : ℝ)/A.card*((A.card-k)/(A.card-1)) by dsimp [γ]; rw [div_mul_div_comm]]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith))
  have h4 : (∑ x ∈ A, ((c x)^2)^2) ≤ M*(∑ x ∈ A, |c x|^3) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_right (hC x hx) (pow_nonneg (abs_nonneg (c x)) 3)
    calc
      _ = |c x| *|c x|^3 := by rw [show |c x| *|c x|^3 = (|c x|^2)^2 by ring,sq_abs]
      _ ≤ _ := h
  change γ*((∑ x ∈ A, (c x^2)^2)-(A.card : ℝ)*(T/A.card)^2) ≤ _
  have hle : (∑ x ∈ A, (c x^2)^2)-(A.card : ℝ)*(T/A.card)^2 ≤ M*(∑ x ∈ A, |c x|^3) :=
    (sub_le_self _ (by positivity)).trans h4
  exact (mul_le_mul_of_nonneg_left hle hγ₀).trans
    ((mul_le_mul_of_nonneg_right hγ (by positivity)).trans_eq (by ring))


/-- In a disjoint central pair, the conditional mean is the negative
score already exposed, multiplied by the exact remaining sampling
fraction. -/
theorem conditional_disjoint_score_mean (A U : Finset α) (hU : U ⊆ A) (k : ℕ)
    (hk : k ≤ (A \ U).card) (c : α → ℝ) (hc : ∑ x ∈ A, c x = 0) :
    smean (A \ U) k (fun X => ∑ x ∈ X, c x) =
      -((k : ℝ)/(A.card-U.card : ℕ)) * (∑ x ∈ U, c x) := by
  rw [smean_linear hk c,card_sdiff_of_subset hU]
  have hu := sum_sdiff hU (f := c)
  rw [hc] at hu
  linarith only [congrArg (fun z : ℝ => ((k : ℝ)/(A.card-U.card : ℕ))*z) hu]

/-- An evenly split central union has half its score as conditional
mean on each part, including the empty limiting case. -/
theorem conditional_half_union_score_mean (A : Finset α) (k : ℕ)
    (hA : A.card = 2*k) (c : α → ℝ) :
    smean A k (fun X => ∑ x ∈ X, c x) = (1/2)*(∑ x ∈ A, c x) := by
  rw [smean_linear (by omega : k ≤ A.card) c]
  by_cases hk : k = 0
  · subst k
    have ha : A = ∅ := card_eq_zero.mp (by simpa using hA)
    simp [ha]
  · rw [hA, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]

end WindowTree
