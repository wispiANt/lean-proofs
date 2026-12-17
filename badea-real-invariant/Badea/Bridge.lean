module

public import Badea.Passage
public import Badea.Obstruction

@[expose] public section
open Filter Topology Polynomial
namespace Badea

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : canStep)
  (J : ∀ n, EAt h n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] EAt h n)
  (hj : ∀ n x, J (n+1) (inc h n x) = J n x) (hd : Dense (⋃ n, Set.range (J n)))
  (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
  (T C : H →L[ℝ] H)
  (ht : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (U h n) x) atTop (𝓝 (T x)))
  (hc : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (D h n) x) atTop (𝓝 (C x)))

omit [CompleteSpace H] in
include hp hP ht in
theorem tower_quasinilpotent [Nontrivial H] :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  refine fast_quasinilpotent _ T (extended_U h J P hP hp) ht (fun n => (stage h n).q)
    (fun n _ => (stage h n).pos) ?_ ?_
  · intro k _
    rw [← extendStage_pow _ _ (hp k) _ _ (stage h k).pos]
    unfold U gen
    rw [← map_pow, (stage h k).cyclic.pow_eq_zero, map_zero, map_zero]
  · intro k _ n hn
    rw [← extendStage_pow _ _ (hp (n+1)) _ _ (stage h k).pos,
      ← extendStage_pow _ _ (hp n) _ _ (stage h k).pos,
      extendStage_norm _ _ (hp (n+1)) (hP (n+1)), extendStage_norm _ _ (hp n) (hP n)]
    exact power_step h k n hn

include hj hd hp hP ht hc
set_option maxHeartbeats 1200000 in
theorem tower_monomials (x : H) :
    Tendsto (fun n => (edge h n).a • (T ^ (2*(stage h n).q)) x) atTop (𝓝 ((C*T) x)) := by
  have hq (z : H) : Tendsto (fun n => extendStage (J n) (P n) (D h n * U h n) z)
      atTop (𝓝 ((C*T) z)) := by
    apply (strong_mul (extended_D h J P hP hp) hc ht z).congr'
    exact Eventually.of_forall fun n => by simp only [extendStage_mul _ _ (hp n)]
  refine varying_monomials (inc h) J P hj hd hP hp (U h) (fun n => D h n * U h n)
    T (C*T) (U_norm h) ht hq (fun n => (edge h n).a) (fun n => 2*(stage h n).q)
    (fun n => Nat.mul_pos (by decide) (stage h n).pos) (loss h) (loss_sum h)
    (fun n => (loss_pos h n).le) ?_ (fun n => (edge h n).approx)
    (fun k n hn => (real_step h k n hn).1) (fun k n hn => (real_step h k n hn).2) x
  intro n
  exact (edge h n).bound.trans ((add_le_add (D_norm h n)
    ((loss_le h n).trans (half_small _))).trans (by norm_num))

end Badea
