module

public import CancellativeFive.LocalMoments
public import CancellativeFive.DegreeMoments

@[expose] public section

namespace CancellativeFive.Weighted
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

omit [DecidableEq V] in
theorem centered_square (hx : x ∈ Simplex V) {s r : ℝ}
    (hs : ∑ i, x i ^ 2 = s) (hr : ∑ i, x i ^ 3 = r) :
    ∑ i, x i * (x i - s)^2 = r - s^2 := by
  have eq (i) : x i * (x i - s)^2 = x i^3 - 2*s*x i^2 + s^2*x i := by ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hs,hr,hx.2]
  ring

theorem weighted_mean (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    {s : ℝ} (hs : ∑ i, x i^2 = s) :
    avgE H x (fun E => ∑ i ∈ E, x i) = 5*s := by
  simpa only [← pow_two,hs] using avgE_edge_sum hc hx pos hp hm x

theorem weighted_var (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    {s r : ℝ} (hs : ∑ i, x i^2 = s) (hr : ∑ i, x i^3 = r) :
    avgE H x (fun E => ((∑ i ∈ E, x i) - 5*s)^2) ≤ 5*(r-s^2) := by
  have h := avgE_variance hc hx pos hp hm (fun i => x i - s) (by
    simp only [mul_sub,← pow_two,sum_sub_distrib,← sum_mul,hx.2,hs,one_mul,sub_self])
  rw [centered_square hx hs hr] at h
  refine le_of_eq_of_le (avgE_congr ?_) h
  intro E he
  simp [sum_sub_distrib,hc.1 E he]

theorem centered_var (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    {s r : ℝ} (hs : ∑ i, x i^2 = s) (hr : ∑ i, x i^3 = r) (hs' : s ≤ 77/1000) :
    avgE H x (fun E => ((∑ i ∈ E, x i^2) - 2*s*(∑ i ∈ E, x i) + 5*s^2 - 5*(r-s^2))^2)
      ≤ 5*(1/5-s)^2*(r-s^2) := by
  let v := r-s^2
  let a := fun i => (x i - s)^2
  have ha : ∑ i, x i * a i = v := centered_square hx hs hr
  have h := avgE_variance hc hx pos hp hm (fun i => a i - v) (by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hx.2,ha,one_mul,sub_self])
  have h4 : ∑ i, x i * (a i)^2 ≤ (1/5-s)^2*v := by
    conv_rhs => rw [← ha, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have cap := local_cap hc hx pos hp hm i
    have u : a i ≤ (1/5-s)^2 := by
      dsimp [a]
      nlinarith only [mul_nonneg (show 0 ≤ 1/5-x i by linarith)
        (show 0 ≤ 1/5+x i-2*s by linarith [pos i])]
    have m := mul_le_mul_of_nonneg_right u (mul_nonneg (hx.1 i) (show 0 ≤ a i from sq_nonneg _))
    nlinarith only [m]
  refine le_trans (le_of_eq_of_le (avgE_congr ?_) h) ?_
  · intro E he
    have eq (i) : a i - v = x i^2 - 2*s*x i + s^2 - v := by unfold a; ring
    simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc.1 E he]
    push_cast
    rfl
  · have eq (i) : x i * (a i-v)^2 = x i * a i^2 - 2*v*(x i*a i) + v^2*x i := by ring
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,ha,hx.2]
    change _ ≤ 5*(1/5-s)^2*v
    nlinarith only [h4,sq_nonneg v]

end CancellativeFive.Weighted
