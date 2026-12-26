module

public import CancellativeFive.EdgeVariance
public import CancellativeFive.Signs

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

private theorem upper_point (X Y Z s r e₂ e₃ : ℝ) (hX : 0 ≤ X) (hs : s ≤ 77/1000) :
    2*(1/5-s)*(3*e₃ - 3*e₂*X + 2*X^2 - 4/3*X^3 + Y - X*Y - 2/3*Z) ≤
    2*(1/5-s)*(3*e₃ - 3*e₂*X + 2*(5*s)^2 - 4/3*(5*s)^3 +
      (4*(5*s)-4*(5*s)^2)*(X-5*s) + Y - 5*s*Y - 5*r*X + 25*s*r - 2/3*Z) +
    (2*(1/5-s)*(2-46*s/3)+(1/5-s)^2)*(X-5*s)^2 +
    (Y-2*s*X+5*s^2-5*(r-s^2))^2 := by
  have h := mul_nonneg (show 0 ≤ (1/5-s)*X from mul_nonneg (by linarith) hX)
    (sq_nonneg (X-5*s))
  linarith only [h, sq_nonneg ((1/5-s)*(X-5*s)+(Y-2*s*X+5*s^2-5*(r-s^2)))]

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

private theorem rhs_identity (hx : x ∈ Simplex V) (E : Finset V) :
    3 * esym (univ \ E) 3 x + esym E 3 x + (1 - 2 * (∑ i ∈ E, x i)) * esym E 2 x =
    3 * esym univ 3 x - 3 * esym univ 2 x * (∑ i ∈ E, x i) + 2 * (∑ i ∈ E, x i)^2 -
    4/3 * (∑ i ∈ E, x i)^3 + (∑ i ∈ E, x i^2) -
    (∑ i ∈ E, x i) * (∑ i ∈ E, x i^2) - 2/3 * (∑ i ∈ E, x i^3) := by
  have eq (f : V → ℝ) : ∑ i ∈ univ \ E, f i = ∑ i, f i - ∑ i ∈ E, f i :=
    eq_sub_of_add_eq (sum_sdiff (subset_univ _))
  have ho := (newton (univ \ E) x).2.2
  rw [eq,eq,eq,hx.2] at ho
  obtain ⟨_,h2,h3⟩ := newton univ x
  rw [hx.2] at h2 h3
  obtain ⟨_,he2,he3⟩ := newton E x
  linarith only [ho,h2,h3,he2,he3,congrArg (fun t => t * ∑ i ∈ E, x i) h2,
    congrArg (fun t => t * ∑ i ∈ E, x i) he2]

set_option maxHeartbeats 1000000 in
theorem cov_upper (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    {s r : ℝ} (hs : ∑ i, x i^2 = s) (hr : ∑ i, x i^3 = r) (hs' : s ≤ 77/1000) :
    avgE H x (fun E => 3 * esym (univ \ E) 3 x + esym E 3 x +
        (1 - 2 * (∑ i ∈ E, x i)) * esym E 2 x) ≤
      3 * esym univ 3 x - 3 * esym univ 2 x * (5*s) + 2 * (5*s)^2 + 5*r -
      39/25*(5*s)^3 + (11-340*s/3)*(r-s^2) := by
  let X := fun E : Finset V => ∑ i ∈ E, x i
  let Y := fun E : Finset V => ∑ i ∈ E, x i^2
  let Z := fun E : Finset V => ∑ i ∈ E, x i^3
  have hx' : avgE H x X = 5*s := weighted_mean hc hx pos hp hm hs
  have hy : avgE H x Y = 5*r := by
    unfold Y
    rw [avgE_edge_sum hc hx pos hp hm (fun i => x i^2),← hr]
    simp_rw [← pow_succ']
  have hz : avgE H x Z = 5 * ∑ i, x i^4 := by
    unfold Z
    rw [avgE_edge_sum hc hx pos hp hm (fun i => x i^3)]
    simp_rw [← pow_succ']
  have h4 : 0 ≤ ∑ i, x i^4 - 2*s*r + s^2*s := by
    have l : 0 ≤ ∑ i, (x i * (x i-s))^2 := sum_nonneg fun _ _ => sq_nonneg _
    have eq (i) : (x i * (x i-s))^2 = x i^4 - 2*s*x i^3 + s^2*x i^2 := by ring
    simpa only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,hs,hr] using l
  let b := 1/5-s
  let d := 2*b*(2-46*s/3)+b^2
  have hb : 0 < b := by unfold b; linarith
  have hd : 0 ≤ d := add_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have h := avgE_mono hx.1 hp (fun E _ =>
    upper_point (X E) (Y E) (Z E) s r (esym univ 2 x) (esym univ 3 x)
      (sum_nonneg fun i _ => hx.1 i) hs')
  rw [avgE_congr (fun E _ => rhs_identity hx E)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  rw [← avgE_mul_left]
  refine h.trans ?_
  rw [avgE_add,avgE_add,avgE_mul_left,avgE_mul_left]
  apply le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (weighted_var hc hx pos hp hm hs hr) hd))
    (centered_var hc hx pos hp hm hs hr hs'))
  simp only [avgE_add,avgE_sub,avgE_mul_left,avgE_const hp,hx',hy,hz]
  unfold d b
  unfold b at hb
  linarith only [mul_nonneg hb.le h4]

end CancellativeFive.Weighted
