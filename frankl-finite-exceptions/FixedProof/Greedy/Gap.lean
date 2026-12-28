module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Joined.Last.LevelsB
public import Joined.Last.LevelsD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import FixedProof.Last.LevelsC
public import Joined.Last.LevelsE

@[expose] public section

/-! Lemma 33: the variance of a function of a uniform `A`-set is bounded by one random exchange (from Lemma 24 (b)). -/
open Finset
open scoped BigOperators InnerProductSpace

namespace Last.Lev
variable {α : Type*} [DecidableEq α] {I : Finset α} {A : ℕ}

theorem pr_self (x : E I A) (j : ℕ) : ⟪pr I A j x, x⟫_ℝ = ‖pr I A j x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← pr_symm, pr_of_mem (pr_mem x), ite_eq_left rfl]

/-- the part of degree zero vanishes for mean zero -/
theorem pr_zero {x : E I A} (h : ∑ X, x X = 0) : pr I A 0 x = 0 := by
  obtain ⟨a, ha⟩ := V_one (g := pr I A 0 x) ((Submodule.mem_inf.mp (pr_mem x)).1)
  have h1 := pr_self x 0
  rw [PiLp.inner_apply] at h1
  have h2 : ∑ X, ⟪(pr I A 0 x) X, x X⟫_ℝ = 0 := by
    rw [sum_congr rfl fun X _ => by rw [ha X]]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← sum_mul, h, zero_mul]
  rw [h2] at h1
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1.symm)

theorem gap_inner (hA : 0 < A) (hM : A < I.card) {x : E I A} (h : ∑ X, x X = 0) :
    (I.card : ℝ) / (A * (I.card - A)) * ‖x‖ ^ 2 ≤ ⟪x - Ex I A x, x⟫_ℝ := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have M0 : (0 : ℝ) < I.card - A := by rw [sub_pos]; exact_mod_cast hM
  have e : x - Ex I A x = ∑ j ∈ range (A + 1), (j * (I.card - j + 1) / (A * (I.card - A)) : ℝ) • pr I A j x := by
    conv_lhs => rw [← pr_sum x]
    rw [map_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [Ex_scalar hA hM (pr_mem x), sub_smul, one_smul, sub_sub_cancel]
  rw [e, sum_inner, norm_split x, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [real_inner_smul_left, pr_self]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pr_zero h]; simp
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  gcongr
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have h2 : (j : ℝ) ≤ I.card := by exact_mod_cast (by have := mem_range.mp hj; omega : j ≤ I.card)
  nlinarith

theorem exc_one (hA : 0 < A) (hM : A < I.card) {X : Finset α} (hX : X ∈ powersetCard A I) (c : ℝ) : exc I (fun _ => c) X = c := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  have p1 : (I \ X).Nonempty := card_pos.mp (by rw [card_out hX]; omega)
  have p2 : X.Nonempty := card_pos.mp (by omega)
  rw [exc_apply, expect_const p1, expect_const p2]

/-- the mean of an exchange is the mean -/
theorem sum_exc (hA : 0 < A) (hM : A < I.card) (g : Finset α → ℝ) : ∑ X ∈ powersetCard A I, exc I g X = ∑ X ∈ powersetCard A I, g X := by
  have h := Ex_symm (I := I) (A := A) (res I A g) (res I A fun _ => 1)
  rw [Ex_res, Ex_res, inner_res, inner_res] at h
  simp only [mul_one] at h
  rw [h]
  exact sum_congr rfl fun X hX => by rw [exc_one hA hM hX, mul_one]

/-- **Variance and one exchange**, for a function of mean zero. -/
theorem gap (hA : 0 < A) (hM : A < I.card) {g : Finset α → ℝ} (h : ∑ X ∈ powersetCard A I, g X = 0) :
    ms I A g ≤ (A : ℝ) * (I.card - A) / I.card * (1 / 2 * 𝔼 X ∈ powersetCard A I, 𝔼 x ∈ X, 𝔼 y ∈ I \ X, (g (insert y (X.erase x)) - g X) ^ 2) := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have M0 : (0 : ℝ) < I.card - A := by rw [sub_pos]; exact_mod_cast hM
  have M1 : (0 : ℝ) < I.card := by linarith
  have C0 : (0 : ℝ) < I.card.choose A := by exact_mod_cast Nat.choose_pos hM.le
  have key := gap_inner hA hM (x := res I A g) (by rw [← h, ← sum_coe_sort (powersetCard A I)]; exact sum_congr rfl fun X _ => rfl)
  have e1 : ∀ X ∈ powersetCard A I, 𝔼 x ∈ X, 𝔼 y ∈ I \ X, (g (insert y (X.erase x)) - g X) ^ 2 =
      exc I (fun Y => g Y ^ 2) X - 2 * g X * exc I g X + g X ^ 2 := fun X hX => by
    have := exc_one hA hM hX (g X ^ 2)
    rw [exc_apply] at this
    rw [exc_apply, exc_apply]
    refine Eq.trans ?_ (congrArg (_ + ·) this)
    simp only [mul_expect, ← expect_sub_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by ring
  have e2 : 1 / 2 * ∑ X ∈ powersetCard A I, 𝔼 x ∈ X, 𝔼 y ∈ I \ X, (g (insert y (X.erase x)) - g X) ^ 2 =
      ⟪res I A g - Ex I A (res I A g), res I A g⟫_ℝ := by
    rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, sum_exc hA hM, inner_sub_left, Ex_res, inner_res, inner_res]
    have : ∑ X ∈ powersetCard A I, 2 * g X * exc I g X = 2 * ∑ X ∈ powersetCard A I, exc I g X * g X := by
      rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
    rw [this, sum_congr rfl fun X _ => sq (g X)]; ring
  rw [ms_eq, expect_eq_sum_div_card, card_powersetCard, ← mul_div_assoc, e2, ← mul_div_assoc]
  gcongr
  calc ‖res I A g‖ ^ 2 = (A : ℝ) * (I.card - A) / I.card * ((I.card : ℝ) / (A * (I.card - A)) * ‖res I A g‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr

end Last.Lev
