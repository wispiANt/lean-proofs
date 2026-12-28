module

public import FixedProof.Locate.Tilt0
public import FixedProof.Locate.Regress

@[expose] public section

/-!
# Lemma 50

The density of a block of pure width `m`, `|m - w| ≤ r`, is `1/2 - λ_{t-1} / (r √(2 π p (1 - p))) + O(1 / √w)`.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate
variable {n d : ℕ}

/-- `E` as a sum over the `d`-sets -/
lemma E_ind (d : ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    E d (fun X => if P X then 1 else 0) = ((univ.filter fun X : Finset (Fin n) => X.card = d ∧ P X).card : ℝ) / n.choose d := by
  unfold E; rw [smean_eq]
  rw [sum_boole, card_univ, Fintype.card_fin]
  have : (powersetCard d (univ : Finset (Fin n))).filter P = univ.filter fun X : Finset (Fin n) => X.card = d ∧ P X := by
    ext X; simp [mem_powersetCard]
  rw [this]

/-- the density of a family of `d`-sets -/
lemma density {F : Finset (Finset (Fin n))} (hF : Last.Sized d F) : E d (Last.ind F) = (F.card : ℝ) / n.choose d := by
  have := E_ind d fun X => X ∈ F
  unfold Last.ind
  rw [this]; congr 3; ext X; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hF X h, h⟩⟩

/-- `|Φ y - 1/2 - φ(0) y| ≤ |y|³` -/
lemma Phi_taylor (y : ℝ) : |Phi y - 1 / 2 - phi 0 * y| ≤ |y| ^ 3 := by
  have h1 : ∀ x ∈ Set.uIcc 0 y, HasDerivWithinAt (fun x => Phi x - phi 0 * x) (phi x - phi 0) (Set.uIcc 0 y) x := fun x _ => by
    have := (hasDerivAt_Phi x).sub ((hasDerivAt_id x).const_mul (phi 0))
    rw [mul_one] at this; exact this.hasDerivWithinAt
  have h2 : ∀ x ∈ Set.uIcc 0 y, ‖phi x - phi 0‖ ≤ |y| ^ 2 := fun x hx => by
    have hx' : |x| ≤ |y| := by
      have := Set.abs_sub_left_of_mem_uIcc hx; simpa using this
    have h3 := phi_le_zero x
    have h4 : phi 0 * (1 - x ^ 2 / 2) ≤ phi x := by
      have : phi x = phi 0 * Real.exp (-x ^ 2 / 2) := by unfold phi; simp; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (phi_pos 0).le
      have := Real.add_one_le_exp (-x ^ 2 / 2); linarith
    have h5 := phi_zero_lt
    have h6 : x ^ 2 ≤ |y| ^ 2 := by rw [← sq_abs x]; gcongr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg x, phi_pos 0]
  have := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Phi_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
  calc _ = |Phi y - phi 0 * y - 1 / 2| := by congr 1; ring
    _ ≤ |y| ^ 2 * |y| := this
    _ = _ := by ring

/-- the prefix vector `V_m = 1_{[m]} - m / n` -/
noncomputable def pre (n m : ℕ) (x : Fin n) : ℝ := (if x.val < m then 1 else 0) - (m : ℝ) / n

lemma sum_pre {m : ℕ} (hm : m ≤ n) (hn : 0 < n) : ∑ x, pre n m x = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold pre
  rw [sum_sub_distrib, sum_boole, prefix_card hm]; simp; field_simp; ring

lemma sum_pre_sq {m : ℕ} (hm : m ≤ n) (hn : 0 < n) : ∑ x, pre n m x ^ 2 = m * (1 - m / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∀ x : Fin n, pre n m x ^ 2 = (1 - 2 * ((m : ℝ) / n)) * (if x.val < m then 1 else 0) + ((m : ℝ) / n) ^ 2 := fun x => by
    unfold pre; split <;> ring
  simp only [this, sum_add_distrib, ← mul_sum, sum_boole, prefix_card hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma lin_pre {m : ℕ} (X : Finset (Fin n)) (hX : X.card = d) : Last.lin (pre n m) X = (X ∩ Last.inside n m).card - (d : ℝ) * m / n := by
  unfold Last.lin pre
  rw [sum_sub_distrib, sum_boole, sum_const, hX, nsmul_eq_mul, mul_div_assoc]
  congr 3; ext x; simp [Last.inside]

/-- normal approximation of the number of labels in a prefix -/
lemma prefix_cdf (h0 : 0 < d) (h : d < n) {m : ℕ} (hm0 : 0 < m) (hm : m < n) (y : ℝ) :
    |E d (fun X => if ((X ∩ Last.inside n m).card : ℝ) ≤ y then 1 else 0) -
        Phi ((y - d * m / n) / (√(m * (1 - m / n)) * √(vf n d)))| ≤
      10 / √(m * (1 - m / n)) / √((d : ℝ) / n * (1 - d / n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn : (m : ℝ) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast hm)
  set L := √((m : ℝ) * (1 - m / n)) with hL
  have L0 : 0 < L := Real.sqrt_pos.2 (mul_pos hm0' (by linarith))
  have L2 : L ^ 2 = m * (1 - m / n) := Real.sq_sqrt (mul_nonneg hm0'.le (by linarith))
  have v0 := Real.sqrt_pos.2 (vf_pos h0 h)
  have := slice_kolmogorov (M := (univ : Finset (Fin n))) (k := d) h0 (by simpa using h) (c := fun x => pre n m x / L)
    (by rw [← sum_div, sum_pre hm.le (by omega), zero_div])
    (by simp only [div_pow, ← sum_div]; rw [sum_pre_sq hm.le (by omega), L2, div_self (by rw [← L2]; positivity)]) (γ := 1 / L)
    (fun x _ => by
      rw [abs_div, abs_of_pos L0]
      refine div_le_div_of_nonneg_right ?_ L0.le
      have q0 : 0 ≤ (m : ℝ) / n := by positivity
      unfold pre; rw [abs_le]; split <;> constructor <;> linarith)
    ((y - d * m / n) / (L * √(vf n d)))
  rw [card_univ, Fintype.card_fin, vfac_eq] at this
  rw [mul_one_div] at this
  convert this using 3
  unfold E sprob
  refine smean_congr fun X _ hX => ?_
  have e1 : ∑ x ∈ X, pre n m x / L = Last.lin (pre n m) X / L := by unfold Last.lin; rw [sum_div]
  have e2 : √(vf n d) * ((y - d * m / n) / (L * √(vf n d))) = (y - d * m / n) / L := by field_simp
  have e3 : (((X ∩ Last.inside n m).card : ℝ) ≤ y) ↔ ∑ x ∈ X, pre n m x / L ≤ √(vf n d) * ((y - d * m / n) / (L * √(vf n d))) := by
    rw [e1, e2, lin_pre X hX, div_le_div_iff_of_pos_right L0, sub_le_sub_iff_right]
  by_cases hc : ((X ∩ Last.inside n m).card : ℝ) ≤ y
  · rw [ite_eq_left hc, ite_eq_left (e3.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (e3.2 h))]

end Locate
