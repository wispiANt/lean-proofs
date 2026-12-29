module
public import Critical.TiltGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem triple_sum {b : ℕ} {z : ℝ} (l : a+b+d+1 = n)
    (_hx : x ∈ Set.Ioo (0:ℝ) 1) (_hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (q : x+y+z = 1)
    (u : 1/3 ≤ 1-x) (v : 1/3 ≤ 1-y) (w : z ≤ 1/54)
    (h : 1-cdf n z d ≤ 1/2) (e : 0 < ε) (g : z*(1-cdf n z d) ≤ (1/20000)*ε) :
    cdf n x a+cdf n y b-1 ≤ √ε := by
  let p : Fin 3 → ℝ := ![1-x,1-y,1-z]
  let c : Fin 3 → ℕ := ![a,b,d]
  have hp : Parameters p := by
    refine ⟨by decide,?_,?_⟩
    · intro i
      fin_cases i <;> simp [p] <;> constructor <;> linarith [_hx.1,_hx.2,_hy.1,_hy.2,hz.1,hz.2]
    simp [p,Fin.sum_univ_succ]; linarith
  have L : (∑ m, c m)+1 = n := by simpa [c,Fin.sum_univ_succ,add_assoc] using l
  have t : One.rest (0:Fin 3) 1 = {2} := by decide
  have z' : TwoRow.share p (One.rest 0 1) = z := by simp [t,TwoRow.share,p]
  have f : failures p (One.rest 0 1) (balls n c) = 1-cdf n z d := by
    simp [t,failures,p,c,cdf,balls]
  have m := coarse_sum hp (i := 0) (j := 1) (by decide) (by norm_num : (0:ℝ)<1/3)
    u v (by rw [z']; linarith) (show 0 < 18*z by linarith [hz.1])
    (by linarith) (by rw [z']; linarith) (valid_balls L)
  rw [f,show mass p (balls n c) 0 = cdf n x a by simp [mass,p,cdf,balls,c],
    show mass p (balls n c) 1 = cdf n y b by simp [mass,p,cdf,balls,c]] at m
  have P : 1/2 ≤ success p (One.rest 0 1) (balls n c) := by
    have j : 1-success p (One.rest 0 1) (balls n c) ≤ failures p (One.rest 0 1) (balls n c) :=
      success_union hp _ _
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < success p (One.rest 0 1) (balls n c) by linarith)
  refine m.trans (le_trans ?_ (mul_le_mul_of_nonneg_left P (sqrt_nonneg ε)))
  have D : 0 ≤ 1-cdf n z d := sub_nonneg.mpr (mass_mem hz _).2
  have a := hz.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt D,sq_sqrt (by positivity),mul_pow,sq_sqrt e.le]
  linarith

theorem no_extra {K : ℝ} (w : 0 < K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n a b d : ℕ}, a+b+d+1 = n →
      1-cdf n ε d ≤ ρ → 1-4*√ε ≤ cdf n (1/3) a+cdf n (1-1/3-ε) b →
      cdf n (1/3) a ≤ 3/5 → n*(1/3:ℝ)-√n ≤ a →
      40 ≤ K*μ (1/3) (cutoff n (n*(1/3)-2*√n)) → d = 0 := by
  obtain ⟨ρ,r,h⟩ := rare_tilt w (by norm_num : (0:ℝ)<1/20000)
  refine ⟨ρ,r,?_⟩
  have y := eps_zero.add (eps_zero.sqrt.const_mul K)
  filter_upwards [self_mem_nhdsWithin,y.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)+K*√0 < 1/54)),eps_zero.sqrt.eventually
    (gt_mem_nhds (by norm_num : √(0:ℝ) < 1/100))] with ε e u v
  intro n a b d l m s t z g
  by_contra! D
  have E : 0 < ε := e
  have N : 1 ≤ n := by omega
  obtain ⟨p,q,j,_⟩ := delta_props w E N
  have L : ε+delta K ε n ≤ 1/54 := by linarith
  obtain ⟨i,o⟩ := h E (by linarith) N (by omega : 1 ≤ d) (by linarith) m
  have X : 1/3-delta K ε n ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> linarith
  have f := triple_sum l X (show 1-1/3-ε ∈ Set.Ioo (0:ℝ) 1 by constructor <;> linarith)
    (show ε+delta K ε n ∈ Set.Ioo (0:ℝ) 1 by constructor <;> linarith)
    (by ring) (by linarith) (by linarith) L i E o
  have a' : 1/4 ≤ 1-cdf n (1/3-delta K ε n) a := by linarith
  have b' := tilt_gain (by constructor <;> norm_num : (1:ℝ)/3 ∈ Set.Ioo (0:ℝ) 1)
    X (by linarith) z
  rw [sub_sub_cancel,mul_comm (√_),j,mul_right_comm K] at b'
  have c := mul_le_mul_of_nonneg_right g (sqrt_nonneg ε)
  linarith only [c,s,f,b',sqrt_pos.mpr E,mul_le_mul_of_nonneg_left a'
    ((show 0 ≤ 40*√ε by positivity).trans c)]
end Critical.Obstruction
