module

public import FixedProof.TiltMomentAtCut
public import FixedProof.WeightedDesignation
public import FixedProof.Greedy.Lemma32

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

set_option maxHeartbeats 800000 in
/-- Transfer the uniform exception to the actual designated tilt, with
an explicit second-moment constant in terms of the tilt cap and norm. -/
theorem tilted_designation_exception {n m t u d K B L r : ℕ}
    (f : Test n m d K B L) (rep : Finset ℕ)
    {φ : Fin n → ℝ} {ε κ β C Q E : ℝ} (g : Mildly r n t u m φ ε κ β)
    (cap : ∀ x, |φ x| ≤ C) (hnorm : κ * normSq φ ≤ Q)
    (ht : 1 ≤ t) (hm : 0 < m) (hmn : m < n)
    (hfiti : t - 1 ≤ m) (hfito : u + t - 1 ≤ n - m)
    (mass : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ E) :
    dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else tilt n m t u φ H R) (fun _ => 1) ≤
      √(Real.exp (8 * (Q / ε ^ 2) * Real.exp (4 * C / ε)) * E) := by
  apply weighted_designation_exception f rep (tilt n m t u φ) mass
  have cardI : (inside n m).card = m := card_inside hmn.le
  have cardO : ((inside n m)ᶜ).card = n - m := by rw [card_compl, Fintype.card_fin, cardI]
  have posI : (inside n m).Nonempty := card_pos.mp (by rwa [cardI])
  have posO : ((inside n m)ᶜ).Nonempty := card_pos.mp (by rw [cardO]; omega)
  have subI : holes n m t ⊆ inside n m := by
    intro x hx
    simp only [holes, mem_filter, mem_univ, true_and] at hx
    exact mem_inside.mpr hx.2
  have subO : reps n (u + t - 1) ⊆ (inside n m)ᶜ := by
    intro x hx
    simp only [reps, mem_filter, mem_univ, true_and] at hx
    exact mem_compl.mpr fun h => by have := mem_inside.mp h; omega
  have H := tilt_second_moment φ g.e0 g.e1 (wt_pos g) cap posI posO
    subI subO (card_holes hfiti hmn.le ht) (card_reps (hfito.trans (Nat.sub_le _ _)))
  rw [cardI, cardO] at H
  refine H.trans (Real.exp_le_exp.mpr ?_)
  have a : ((t - 1 : ℕ) : ℝ) / m ≤ κ :=
    (div_le_iff₀ (by exact_mod_cast hm)).mpr g.hi
  have b : ((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) ≤ κ :=
    (div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hmn)).mpr g.ho
  have norm0 : 0 ≤ normSq φ := sum_nonneg fun _ _ => sq_nonneg _
  have fbound : (((t - 1 : ℕ) : ℝ) / m + ((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ)) * normSq φ ≤ 2 * Q := by
    calc
      _ ≤ (κ + κ) * normSq φ := mul_le_mul_of_nonneg_right (add_le_add a b) norm0
      _ = 2 * (κ * normSq φ) := by ring
      _ ≤ _ := by gcongr
  have d := div_le_div_of_nonneg_right fbound (sq_nonneg ε)
  have ee := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left d (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_nonneg (4 * C / ε))
  convert ee using 1 <;> ring

end Last
