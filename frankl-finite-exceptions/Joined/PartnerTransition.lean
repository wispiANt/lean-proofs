module

public import Joined.PartnerConditioning
public import Joined.PartnerPotential

@[expose] public section

open Finset

namespace WindowRanks

/-- The exponential moment of the next label on one conditioning fiber.
This statement keeps the unnormalized count, including for empty fibers. -/
theorem prefix_column_exp_sum {α : Type*} [DecidableEq α] (I O H : Finset α)
    (k : ℕ) (hd : Disjoint I O) (hH : H ⊆ I) (hk : H.card ≤ k)
    (hfit : k - H.card ≤ O.card) (x : α) (hx : x ∈ O) (t : ℝ) :
    let p : ℝ := (k - H.card : ℕ) / (O.card : ℝ)
    ∑ X ∈ sliceWithPrefix I O H k, Real.exp (t * (boolCount (decide (x ∈ X)) - p)) =
      (sliceWithPrefix I O H k).card * Real.exp (bernoulliLogMGF p t) := by
  classical
  let G := sliceWithPrefix I O H k
  let good := G.filter (fun X => x ∈ X)
  let bad := G.filter (fun X => x ∉ X)
  let p : ℝ := (k - H.card : ℕ) / (O.card : ℝ)
  have hN : 0 < (O.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have hcount : (good.card : ℝ) = (G.card : ℝ) * p := by
    have hh := prefix_hit_frequency I O H k hd hH hk hx
    unfold p
    rw [← mul_div_assoc]
    apply (eq_div_iff hN.ne').mpr
    exact_mod_cast hh
  have hcnt : (bad.card : ℝ) = (G.card : ℝ) * (1 - p) := by
    have hc := card_filter_add_card_filter_not (s := G) (fun X => x ∈ X)
    have hc' : (good.card : ℝ) + bad.card = G.card := by exact_mod_cast hc
    linarith only [hcount, hc']
  have hp : p ∈ Set.Icc 0 1 := ⟨by unfold p; positivity,
    (div_le_one hN).mpr (by exact_mod_cast hfit)⟩
  have hmg : 0 < (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
    by_cases hz : p = 0
    · simp [hz]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_nonneg _))
        (mul_pos (lt_of_le_of_ne hp.1 (Ne.symm hz)) (Real.exp_pos _))
  let f (X : Finset α) := Real.exp (t * (boolCount (decide (x ∈ X)) - p))
  change (∑ X ∈ G, f X) = G.card * Real.exp (bernoulliLogMGF p t)
  have hsplit :
      (∑ X ∈ good, f X) + (∑ X ∈ bad, f X) = ∑ X ∈ G, f X :=
    sum_filter_add_sum_filter_not G (fun X => x ∈ X) f
  have hg : (∑ X ∈ good, f X) = (good.card : ℝ) * Real.exp (t * (1 - p)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro X hX
    have h := (mem_filter.mp hX).2
    simp [f, h, boolCount]
  have hb : (∑ X ∈ bad, f X) = (bad.card : ℝ) * Real.exp (-t * p) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro X hX
    have h := (mem_filter.mp hX).2
    simp [f, h, boolCount]
  rw [← hsplit, hg, hb, hcount, hcnt, bernoulliLogMGF, Real.exp_log hmg]
  ring

/-- Conditional mgf of one column of the independent partner rows,
on the fiber of any fixed vector of revealed prefixes. -/
theorem prefix_product_exp_sum {α : Type*} [DecidableEq α]
    (q : ℕ) (I O : Finset α) (H : Fin q → Finset α) (k : ℕ)
    (hd : Disjoint I O) (hH : ∀ i, H i ⊆ I) (hk : ∀ i, (H i).card ≤ k)
    (hfit : ∀ i, k - (H i).card ≤ O.card) (x : α) (hx : x ∈ O) (t : ℝ) :
    let G (i : Fin q) := sliceWithPrefix I O (H i) k
    let p (i : Fin q) : ℝ := (k - (H i).card : ℕ) / (O.card : ℝ)
    (∑ X : ∀ i, ↥(G i),
      Real.exp (t * ∑ i, (boolCount (decide (x ∈ (X i).val)) - p i))) =
      (∏ i, ((G i).card : ℝ)) *
        Real.exp (∑ i, bernoulliLogMGF (p i) t) := by
  classical
  let G (i : Fin q) := sliceWithPrefix I O (H i) k
  let p (i : Fin q) : ℝ := (k - (H i).card : ℕ) / (O.card : ℝ)
  let f (i : Fin q) (X : ↥(G i)) := Real.exp (t * (boolCount (decide (x ∈ X.val)) - p i))
  change (∑ X : ∀ i, ↥(G i),
      Real.exp (t * ∑ i, (boolCount (decide (x ∈ (X i).val)) - p i))) =
      (∏ i, ((G i).card : ℝ)) * Real.exp (∑ i, bernoulliLogMGF (p i) t)
  calc
    _ = ∑ X : ∀ i, ↥(G i), ∏ i, f i (X i) := by simp only [mul_sum, Real.exp_sum, f]
    _ = ∏ i, ∑ X : ↥(G i), f i X := (Fintype.prod_sum f).symm
    _ = ∏ i, ((G i).card : ℝ) * Real.exp (bernoulliLogMGF (p i) t) := by
      apply prod_congr rfl
      intro i _
      exact (Finset.sum_coe_sort _ (fun X => Real.exp (t * (boolCount (decide (x ∈ X)) - p i)))).trans
        (prefix_column_exp_sum I O (H i) k hd (hH i) (hk i) (hfit i) x hx t)
    _ = _ := by rw [prod_mul_distrib, Real.exp_sum]

end WindowRanks
