module

public import Nikiforov.Overlaps
public import Nikiforov.Classes

public section
open Finset Nikiforov.Balanced
namespace Nikiforov.Completion
variable {r n : ℕ} {z : Fin r → ℝ} {k : Fin r}

theorem positive (hr : 2 ≤ r) (hz : ∀ i, 0 < z i) : ∃ i, 0 < lam z i := by
  by_contra! h
  let a : Fin r := ⟨0,by omega⟩
  exact nonzero z hz hr a ((sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp
    (trace_zero z (fun i => (hz i).le)) a (mem_univ _))

theorem secular (hz : ∀ i, 0 < z i) (hk : 0 < lam z k) :
    ∑ i, z i/(lam z k+z i) = 1 := by
  apply mul_right_cancel₀ (overlap_ne z (fun i => (hz i).le) hk)
  rw [sum_mul,one_mul]
  unfold overlap dotProduct
  apply sum_congr rfl
  intro i _
  have hp := add_pos hk (hz i)
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div,div_eq_iff hp.ne',mul_assoc,mul_comm (vec z k i),coordinate,
    ← mul_assoc,← sq,Real.sq_sqrt (hz i).le]
  rfl

theorem normalize (hr : 3 ≤ r) (hz : ∀ i, 0 < z i) (hk : 0 < lam z k) :
    ∃ j, Normal (fun i => z i / lam z k) j := by
  let u := fun i => z i / lam z k
  have hu (i) : 0 < u i := div_pos (hz i) hk
  obtain ⟨j,hj⟩ := positive (by omega) hu
  refine ⟨j,hr,hu,?_⟩
  have hs : ∑ i, u i/(1+u i) = 1 := by
    conv_rhs => rw [← secular hz hk]
    apply sum_congr rfl
    intro i _
    dsimp [u]
    rw [one_add_div hk.ne',div_div_div_cancel_right₀ hk.ne']
  have ht := secular hu hj
  have hd {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ∑ i, u i/(y+u i) < ∑ i, u i/(x+u i) :=
    sum_lt_sum_of_nonempty ⟨k,mem_univ _⟩ fun i _ =>
      div_lt_div_of_pos_left (hu i) (add_pos hx (hu i)) (by linarith)
  change lam u j = 1
  rcases lt_trichotomy (lam u j) 1 with h|h|h
  · exact False.elim ((hd hj h).ne (hs.trans ht.symm))
  · exact h
  exact False.elim ((hd one_pos h).ne (ht.trans hs.symm))

theorem average {c : Fin n → Fin r} (hn : r ≤ n) (hz : ∀ i, 0 < sizes c i)
    (hk : 0 < lam (sizes c) k) :
    2*edges (complete c) ≤ (n:ℝ)*lam (sizes c) k := by
  let ρ := lam (sizes c) k
  have he (i) : 0 ≤ ρ*sizes c i+sizes c i^2-2*n*sizes c i+
      (n:ℝ)^2*(sizes c i/(ρ+sizes c i)) := by
    have hp : 0 < ρ+sizes c i := add_pos hk (hz i)
    field_simp
    nlinarith only [mul_nonneg (hz i).le (sq_nonneg (ρ+sizes c i-n))]
  have H := sum_nonneg (s := univ) fun i _ => he i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sizes,ρ,secular hz hk] at H
  rw [edges_eq hn]
  linarith

end Nikiforov.Completion
