module
public import Critical.BlockLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem pair_cost (hp : Parameters p) (ne : i ≠ j) (x : 1-p i = 1/3)
    (e : p j = 1-p i+ε) (l : 0 < ε) (u : ε ≤ 1/4) {c : Fin r → ℕ}
    (h : (∑ m, c m)+1 = n) (v : ∑ m ∈ One.rest i j, c m = 0) :
    score p (block n c)*(1+n*ε)+(cdf n (1/3) (c i)-1/2)^2 ≤ 1/4+6*ε*√n := by
  rw [pair_score ne p c h v,x]
  let U : Family n := ball univ (c i)
  have b := bias_cost (by norm_num : (0:ℝ)<1/3) le_rfl
    (show 1/3 < p j by linarith) (by linarith) U
  rw [show p j-1/3=ε by linarith] at b
  have y := mass_mem third U
  have z := mass_mem (hp.valid j) U
  have g := mul_le_mul_of_nonneg_left (extra_factor (k := n) hp ne e)
    (mul_nonneg y.1 (sub_nonneg.mpr z.2))
  change μ (1/3) U*(1-μ (p j) U)*_*_+(μ (1/3) U-1/2)^2 ≤ _
  linarith only [g,mul_le_mul_of_nonneg_left (abs_le.mp b).1 y.1,
    mul_le_of_le_one_left (by positivity : 0 ≤ ε*(2*√n/(1/3))) y.2]

private theorem upper_scalar {s P g m ρ : ℝ} (v : 0 < ρ) (u : ρ ≤ 1)
    (w : 3*ρ ≤ η) (h : 0 < s) (y : s ≤ ρ/16) (m' : 0 ≤ m) (a : 96 ≤ ρ*m)
    (l : 1/4-s ≤ P) (p : P*(1+m^2*s^2)+g^2 ≤ 1/4+6*s^2*m)
    (q : coeff-ρ ≤ m*|g|) : P ≤ 1/4-(coeff-η)*s := by
  have e : P ≥ 1/8 := by linarith
  have t : 6*s^2*m ≤ ρ/16*(m^2*s^2) := by
    linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg m' (sq_nonneg s))]
  have b : m^2*s^2 ≤ 16*s := by
    linarith only [p,l,t,mul_le_mul_of_nonneg_right u (sq_nonneg (m*s)),
      mul_le_mul_of_nonneg_right e (sq_nonneg (m*s)),sq_nonneg g]
  have r : (coeff-ρ)*s ≤ m^2*s^2/4+g^2 := by
    have c := sq_nonneg (m*s-2*|g|)
    rw [sub_sq,mul_pow 2,sq_abs] at c
    linarith only [c,mul_le_mul_of_nonneg_right q h.le]
  linarith only [p,t,r,mul_le_mul_of_nonneg_right w h.le,
    mul_le_mul_of_nonneg_right (show 1/4-ρ/16 ≤ P by linarith) (sq_nonneg (m*s)),
    mul_le_mul_of_nonneg_left b v.le]

theorem block_upper (r : ℕ) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε →
    bestBlock p ≤ 1/4-(coeff-η)*√ε := by
  let ρ := min 1 (η/3)
  have a : 0 < ρ := lt_min zero_lt_one (by positivity)
  have b : ρ ≤ 1 := min_le_left _ _
  have q : 3*ρ ≤ η := by linarith [show ρ ≤ η/3 from min_le_right _ _]
  have g : Tendsto (fun n : ℕ => ρ*√n) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop a
  obtain ⟨N,t⟩ := eventually_atTop.1 ((third_gap a).and (g.eventually (eventually_ge_atTop 96)))
  filter_upwards [self_mem_nhdsWithin,block_shape r,large_near r N zero_lt_one,
    sqrt_zero'.eventually (gt_mem_nhds (show 0 < ρ/16 by positivity)),
    eps_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with ε e s h z u
  intro p i j hp ne x y
  have E : 0 < ε := e
  apply csSup_le (s := candidates p)
  · exact ⟨_,1,fun _ => 0,by simp,rfl⟩
  rintro _ ⟨n,c,l,rfl⟩
  by_cases m : 1/4-√ε ≤ score p (block n c)
  · obtain ⟨w,d⟩ := t n (h hp ne x y l m).1
    have p' := pair_cost hp ne x y E u.le l (s hp ne x y l m)
    exact upper_scalar a b q (sqrt_pos.mpr E) z.le (sqrt_nonneg n) d m
      (by rw [sq_sqrt (Nat.cast_nonneg n),sq_sqrt E.le]; exact p') (w (c i))
  linarith only [m,mul_le_mul_of_nonneg_right (show coeff-η ≤ 1 by linarith [coeff_lt]) (sqrt_nonneg ε)]
end Critical.Obstruction
