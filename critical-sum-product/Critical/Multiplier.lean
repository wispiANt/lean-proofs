module
public import Critical.RowError
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Critical.Corr
variable {r t : ℕ} {p c : Fin r → ℝ}

theorem multiplier (hp : Parameters p) (hc : ∑ i, c i = 0) (hg : gaussian p c = G p) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, rate (1-p i) (c i) = a := by
  let j : Fin r := ⟨0,by have := hp.rows; omega⟩
  refine ⟨rate (1-p j) (c j),div_pos (div_pos (phi_pos _) (Phi_mem _).1)
    (sigma_pos (hp.omit j)),fun i => ?_⟩
  let d := fun k : Fin r => (if k = i then (1:ℝ) else 0)-(if k = j then 1 else 0)
  have hd : ∑ k, d k = 0 := by simp [d,sum_sub_distrib]
  let f := fun k x => c k+x*d k
  have e (k) : HasDerivAt (fun x => g (1-p k) (f k x))
      (rate (1-p k) (c k)*d k) 0 := by
    have u := (g_deriv (1-p k) (f k 0)).comp 0
      (((hasDerivAt_id' (0:ℝ)).mul_const (d k)).const_add (c k))
    simpa [f,Function.comp_def] using u
  have w (x : ℝ) : (∑ k, g (1-p k) (f k x)) = log (gaussian p (fun k => f k x)) := by
    simp [g,log_gaussian,sigma_compl]
  have m : IsLocalMax (fun x => ∑ k, g (1-p k) (f k x)) 0 := by
    apply Eventually.of_forall
    intro x
    simp only [w]
    rw [show (fun k => f k 0) = c by ext; simp [f],hg]
    exact log_le_log (prod_pos fun _ _ => (Phi_mem _).1)
      (gaussian_le_G (by simp [f,sum_add_distrib,← mul_sum,hc,hd]) p)
  have y := m.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u := univ) fun k _ => e k)
  simpa [d,mul_sub,sum_sub_distrib,sub_eq_zero] using y

def skew (p c : Fin r → ℝ) (i : Fin r) :=
  (1-2*(1-p i))*(c i/σ (p i))^2

private theorem skew_minor {x y u v : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (h : 1/2 < x) (l : x+y ≤ 1) :
    (2*x-1)/x*(-2*u*v-y*v^2) ≤ (1-2*y)*(u/σ y)^2 := by
  have a := hx.1
  have b := hy.1
  have d := sub_pos.mpr hy.2
  have k : 0 ≤ (2*x-1)/x := div_nonneg (by linarith) a.le
  calc
    _ ≤ (2*x-1)/x*(u^2/y) := by
      apply mul_le_mul_of_nonneg_left _ k
      rw [le_div_iff₀ b]
      linarith [sq_nonneg (u+y*v)]
    _ ≤ _ := by
      rw [div_pow,sigma_sq hy]
      field_simp
      linarith [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg u)]

theorem skew_nonneg (hp : Parameters p) (hc : ∑ i, c i = 0) :
    0 ≤ ∑ i, skew p c i := by
  by_cases h : ∀ i, 1-p i ≤ 1/2
  · exact sum_nonneg fun i _ => mul_nonneg (by linarith [h i]) (sq_nonneg _)
  push Not at h
  obtain ⟨i,hi⟩ := h
  let x := 1-p i
  let v := c i/p i
  let w := (2*x-1)/x
  have a : ∑ j ∈ univ.erase i, c j = -c i := by
    linarith [add_sum_erase univ c (mem_univ i)]
  have b : ∑ j ∈ univ.erase i, (1-p j) = p i := by
    linarith [add_sum_erase univ (fun j => 1-p j) (mem_univ i),hp.critical]
  have e : ∑ j ∈ univ.erase i, w*(-2*c j*v-(1-p j)*v^2) ≤
      ∑ j ∈ univ.erase i, skew p c j := by
    apply sum_le_sum
    intro j hj
    have m := One.pair hp (mem_erase.mp hj).1.symm
    simpa only [skew,sigma_compl] using skew_minor (u := c j) (v := v)
      (hp.omit i) (hp.omit j) hi (by linarith)
  rw [← mul_sum,sum_sub_distrib,← sum_mul,← mul_sum,← sum_mul,a,b] at e
  rw [← add_sum_erase univ _ (mem_univ i)]
  refine le_trans ?_ (add_le_add_right e _)
  apply le_of_eq
  unfold skew w x v
  rw [div_pow,sigma_sq (hp.valid i)]
  have u := (hp.valid i).1
  have z := (hp.omit i).1
  field_simp
  ring

def bracket (p c : Fin r → ℝ) (t : ℕ) :=
  (t:ℝ)-(2*(r:ℝ)-1)/3+(∑ i, skew p c i)/6

theorem bracket_pos (hp : Parameters p) (ht : r ≤ t) (hc : ∑ i, c i = 0) :
    0 < bracket p c t := by
  unfold bracket
  linarith [skew_nonneg hp hc,show (r:ℝ) ≤ t by exact_mod_cast ht,Nat.cast_nonneg (α := ℝ) r]
end Critical.Corr
