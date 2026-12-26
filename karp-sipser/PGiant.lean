module
public import PGiantResample
@[expose] public section
namespace Par
open KS KSRandom Finset Filter Topology Pin KSDouble Bridge
noncomputable section
open scoped Classical

private theorem cut_mass {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) {n : ℕ}
    (hn : 0 < (n:ℝ)) (hq : c/n ≤ 1) (L : ℕ) :
    L*c*ε^2*n * KSAttachment.mass (c/n)
      (fun s : Board n => ¬((W s).card:ℝ) ≤ big (U.net s) + ε*n)
        ≤ 6*n + 6*L*smallCost c L := by
  have hp := div_nonneg hc.le hn.le
  let f := fun s : Board n => ¬((W s).card:ℝ) ≤ big (U.net s) + ε*n
  have a := avg_mono hp hq (V:=Fin n × Fin n) (away_lower he)
  rw [avg_mul_right,avg_ind] at a
  have b := resampling (n:=n) hp hq
  have d := avg_mono hp hq (fun s : Board n => bridge_bound s L)
  rw [avg_mul,avg_add,avg_const,avg_mul] at d
  calc
    _ = L*(c/n*(KSAttachment.mass (c/n) f * (ε*n)^2)) := by
      unfold f
      field_simp
    _ ≤ L*avg (c/n) (fun s : Board n => total (W s) (W s) (marked s)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a hp).trans b) (by positivity)
    _ ≤ _ := d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (dense_count L hc.le hn hq) (by positivity)))

/-- Apart from an arbitrarily small fraction of the original vertex set, the
whole live core lies in a single component with high probability. No assumption
on the size of the core is required. -/
theorem giant {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    U.Typical c (fun n E => ((KS.live (KS.core E)).card:ℝ) ≤ Par.big E + ε*n) := by
  intro z hz
  obtain ⟨L,hL⟩ := exists_nat_gt (12/(c*ε^2*z))
  have lp : 0 < (L:ℝ) := lt_trans (by positivity) hL
  filter_upwards [valid hc.le,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((L:ℝ)*smallCost c L))] with n vn cost
  have hn := vn.1
  apply le_of_mul_le_mul_left _ (show 0 < L*c*ε^2*n by positivity)
  refine le_trans (cut_mass hc he hn vn.2.2.le L) ?_
  have low := (div_lt_iff₀ (by positivity : 0 < c*ε^2*z)).mp hL
  linarith only [cost,mul_lt_mul_of_pos_right low hn]

#print axioms giant
end
end Par
