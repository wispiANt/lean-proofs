module

public import Normalize

@[expose] public section

open Finset Set
noncomputable section
namespace TwoColours
variable {r : ℕ} (C : Clock r)

/-- U a b includes the binomial coefficient. The upper endpoint has
cardinality a+b. The two runs have roots p and p' respectively. -/
structure JointTest (R : ℝ → ℝ) (z : Prices) (dh dy m : ℝ → ℝ)
    (U : ℕ → ℕ → ℝ) : Prop where
  bound : ∀ a, 1 ≤ a → a ≤ r-1 → ∀ b, b ≤ r-1-a →
    ∀ l p p' : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ p' → p' < 1 →
      ((r-1-a).choose b : ℝ) *
        (a * averageCost C R z dh dy m a (a+b-1) l p + ell C R z a (a+b) p') ≤ U a b
  sum : ∀ a, 1 ≤ a → a ≤ r-1 →
    (∑ b ∈ Finset.range (r-1-a+1), U a b) ≤ 127/128

variable {C} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ} {U : ℕ → ℕ → ℝ}

lemma JointTest.scalar (test : JointTest C R z dh dy m U)
    (shape : Shape C R z) (s : SmoothClock C dh dy m)
    (budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p)) : ScalarBound r := by
  let d := fun a k : ℕ => U a (k-a) / (r-1-a).choose (k-a) / a
  refine ⟨C,R,z,d,shape,budget,price,?_,?_⟩
  · intro j hj a ha hak l p p' hl hlp hp hlp' hp'
    let b := j+1-a
    have hk : a+b = j+1 := Nat.add_sub_of_le hak
    have hb : b ≤ r-1-a := by omega
    have h := test.bound a ha (by omega) b hb l p p' hl hlp hp.2 hlp' hp'.2
    rw [hk,Nat.add_sub_cancel,mul_comm] at h
    have hc : (0:ℝ) < (r-1-a).choose b := by exact_mod_cast Nat.choose_pos hb
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    rw [shape.average_eq s hj hak hl hp,late_eq C a (j+1) (by omega) (by omega) R z hp']
    change _ ≤ U a b / (r-1-a).choose b / a
    rw [le_div_iff₀ ha',add_mul,div_mul_cancel₀ _ ha'.ne',le_div_iff₀ hc]
    simpa [mul_comm] using h
  · intro a ha hle
    refine le_trans (le_of_eq (sum_congr rfl fun b hb => ?_)) (test.sum a ha hle)
    have hc : (0:ℝ) < (r-1-a).choose b := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hb))
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    unfold d
    rw [Nat.add_sub_cancel_left]
    field_simp

end TwoColours
