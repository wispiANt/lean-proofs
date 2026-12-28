module

public import Chord.PoissonUnit
public import Chord.PoissonQuantile

@[expose] public section

/-! At unit deficit the shifted Poisson cutoff probabilities increase
strictly with the cutoff rank. -/

open Set

namespace Chord

theorem poisCDF_succ_at_unit_deficit_gt (k : ℕ) :
    poisCDF k ((k : ℝ)+1) < poisCDF (k+1) ((k : ℝ)+2) := by
  let n := k+1
  let z : ℝ := n
  let m (t : ℝ) := Real.exp (-t)*t^n/n.factorial
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hz : 0 < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hD (t : ℝ) :
      HasDerivAt m (Real.exp (-t)*t^(n-1)*(z-t)/n.factorial) t := by
    have h := ((((hasDerivAt_id t).neg.exp).mul ((hasDerivAt_id t).pow n)).div_const (n.factorial : ℝ))
    have he : t^n = t^(n-1)*t := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    convert h using 1
    · rfl
    · simp only [id_eq,Pi.neg_apply,Pi.pow_apply,z]
      rw [he]
      ring
  have hAnti : StrictAntiOn m (Ici z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici z)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hD t).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (pow_pos (hz.trans ht) _))
          (sub_neg.mpr ht)) (by positivity)
  let F : ℝ → ℝ := poisCDF n + fun t => t*m z
  have hF (t : ℝ) : HasDerivAt F (-m t + m z) t := by
    simpa only [id_eq,one_mul] using (poisCDF_hasDerivAt n t).add ((hasDerivAt_id t).mul_const (m z))
  have hMono : StrictMonoOn F (Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici z)
    · exact fun t _ => (hF t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t).deriv]
      have hh := hAnti (mem_Ici.mpr (le_refl z)) (mem_Ici.mpr (le_of_lt ht)) ht
      linarith
  have hstep := hMono (mem_Ici.mpr (le_refl z)) (mem_Ici.mpr (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)))
    (lt_add_one z)
  have hdiff : poisCDF n z = poisCDF k z+m z := by
    unfold poisCDF
    simp only [n,Finset.sum_range_succ (n := k+1),mul_add,m,mul_div_assoc]
  change poisCDF n z+z*m z < poisCDF n (z+1)+(z+1)*m z at hstep
  rw [hdiff] at hstep
  have hfinal : poisCDF k z < poisCDF n (z+1) := by
    linarith only [hstep,show (z+1)*m z=z*m z+m z by ring]
  simpa only [n,z,Nat.cast_succ,add_assoc,one_add_one_eq_two] using hfinal

theorem poisCDF_rank_le_at_unit_deficit {j k : ℕ} (hjk : j ≤ k) :
    poisCDF j ((j : ℝ)+1) ≤ poisCDF k ((k : ℝ)+1) := by
  apply monotone_nat_of_le_succ (f := fun k => poisCDF k ((k : ℝ)+1)) _ hjk
  intro k
  simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using (poisCDF_succ_at_unit_deficit_gt k).le

end Chord
