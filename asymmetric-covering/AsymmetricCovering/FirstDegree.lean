module
public import AsymmetricCovering.FirstVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restoring discarded indicators and moving the variance center. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section

theorem restore {Ω B : Type} [Fintype Ω] [DecidableEq B]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x ≤ 1)
    (W S : Finset B) (hs : S ⊆ W)
    (X : Ω → B → ℝ) (hx : ∀ x b, X x b ∈ Set.Icc (0:ℝ) 1)
    (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (D L e : ℝ)
    (he : |(W.card:ℝ) * q - D| ≤ e)
    (hv : ∑ x, p x * ((∑ w ∈ S, X x w) - S.card * q)^2 ≤ L) :
    ∑ x, p x * ((∑ w ∈ W, X x w) - D)^2 ≤
      2 * (L + ((W \ S).card + e)^2) := by
  let R := W \ S
  have ha (x : Ω) :
      |((∑ w ∈ W, X x w) - D) - ((∑ w ∈ S, X x w) - S.card*q)| ≤ R.card + e := by
    have h1 : |∑ w ∈ R, (X x w - q)| ≤ (R.card:ℝ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      have hu (w : B) (_ : w ∈ R) : |X x w - q| ≤ 1 := by
        obtain ⟨a,b⟩ := hx x w
        rw [abs_le]
        constructor <;> linarith [hq.1,hq.2]
      simpa using sum_le_sum hu
    have heq : ((∑ w ∈ W, X x w) - D) - ((∑ w ∈ S, X x w) - S.card*q) =
        (∑ w ∈ R, (X x w - q)) + (W.card*q - D) := by
      have hs' := sum_sdiff hs (f := X x)
      have hc : (R.card:ℝ) + S.card = W.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hs
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← hs',← hc]
      unfold R
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add h1 he)
  calc
    _ ≤ ∑ x, 2 * (p x * ((∑ w ∈ S, X x w) - S.card * q)^2 + p x * (R.card + e)^2) := by
      apply sum_le_sum
      intro x _
      rw [← mul_add,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hp x)
      have h := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
      rw [sq_abs] at h
      linarith [sq_nonneg ((∑ w ∈ W, X x w) - D - 2 * ((∑ w ∈ S, X x w) - S.card * q))]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hv
        (mul_le_of_le_one_left (sq_nonneg _) ht)) (by norm_num)

variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]

theorem point_degree (F : Frame I A K) (z : Space I K) (hz : first z ≠ 0)
    (p : Space I K → Bool → ℝ) (hp : ∀ y, ∑ u, p y u = 1)
    (hn : ∀ y u, 0 ≤ p y u) (q : ℝ) (hq : ∀ y, p y false = q)
    (ρ : ℝ) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (W : Finset K)
    (D : ℝ) (he : |W.card * q ^ pairs F - D| ≤ 1) :
    ∑ m, weight F z p ρ m * ((∑ w ∈ W, indicator F z m w) - D)^2 ≤
      2 * ((W.card:ℝ) + ((Fintype.card A:ℝ) + 1)^2) := by
  let S := W.filter (regular F z)
  have h₀ : 0 ≤ q := by rw [← hq z]; exact hn _ _
  have h₁ : q ≤ 1 := by
    have h := hp z
    simp [hq] at h
    linarith [hn z true]
  have hw (m) : 0 ≤ weight F z p ρ m := by
    unfold weight
    split
    · exact mul_nonneg hr.1 (prod_nonneg fun b _ => hn _ _)
    · exact le_rfl
  have hw' : (∑ m, weight F z p ρ m) ≤ 1 := by
    rw [weight_sum,absent_law p hp q hq]
    exact (mul_le_of_le_one_left (pow_nonneg h₀ _) hr.2).trans (pow_le_one₀ h₀ h₁)
  have hx (m w) : indicator F z m w ∈ Set.Icc (0:ℝ) 1 := by
    unfold indicator
    split <;> simp
  have hv := point_variance F z p hp hn q hq ρ hr S (fun _ h => (mem_filter.mp h).2)
  have hi : (W \ S).card ≤ Fintype.card A := by
    have hu : W \ S = W.filter (fun w => ¬regular F z w) := by
      ext w
      simp [S]; tauto
    rw [hu]
    exact irregular_targets F hz W
  refine (restore _ hw hw' W S (filter_subset _ _) _ hx _
    ⟨pow_nonneg h₀ _,pow_le_one₀ h₀ h₁⟩ _ _ _ he hv).trans ?_
  gcongr
  exact filter_subset _ _

end
end AsymmetricCovering.Geometry.First
