module
public import CyclicProbability.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Spectrum
open CyclicProbability Filter Topology

theorem family {p : ℕ} (hp : p.Prime) (a : ℕ)
    (A B : Type) [Group A] [Fintype A] [IsCyclic A] [Group B] [Fintype B] [IsCyclic B]
    (ha : Fintype.card A = p^a) (hb : Fintype.card B = p) :
    (cyclicProb (A × B) : ℝ) = 1 / (p : ℝ) + (p - 1 : ℝ) / (p : ℝ)^(2*a+1) := by
  classical
  have sum (G : Type) [Group G] [Fintype G] [IsCyclic G] :
      ∑ x : G, (dedekindPsi (orderOf x) : ℚ) = (Fintype.card G : ℚ)^2 := by
    rw [← card_sq_mul_cyclicProb_eq_sum_dedekindPsi, (cyclicProb_eq_one_iff G).mpr inferInstance, mul_one]
  have row (x : A) :
      ∑ y : B, (dedekindPsi (orderOf (x,y)) : ℚ) =
        (p : ℚ) * dedekindPsi (orderOf x) + if x = 1 then (p : ℚ)^2 - p else 0 := by
    by_cases hx : x = 1
    · simp [hx, Prod.orderOf_mk, sum B, hb]
    have hx' : orderOf x ∣ p^a := ha ▸ orderOf_dvd_card
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hx'
    have hpk : p ∣ orderOf x := by
      rw [hk]
      apply dvd_pow_self
      rintro rfl
      exact hx (orderOf_eq_one_iff.mp (hk.trans (pow_zero p)))
    have ho (y : B) : orderOf (x,y) = orderOf x := by
      have hy : orderOf y ∣ p := hb ▸ orderOf_dvd_card
      rw [Prod.orderOf_mk, Nat.lcm_eq_left (hy.trans hpk)]
    simp [ho, hx, hb]
  have he := card_sq_mul_cyclicProb_eq_sum_dedekindPsi (A × B)
  rw [Fintype.sum_prod_type, Fintype.card_prod] at he
  simp_rw [row] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum A, ha, hb] at he
  simp at he
  have hr := congrArg (Rat.cast : ℚ → ℝ) he
  push_cast at hr
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_add, Nat.mul_comm 2 a, pow_mul, pow_one]
  field_simp
  apply mul_left_cancel₀ hp0
  linarith only [hr]

end Spectrum
