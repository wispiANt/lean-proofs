module
public import Critical.LocalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.Corr

theorem log_error {m y Y h f B C : ℝ} (hm : 0 < m) (hy : m ≤ y)
    (hf : |f| ≤ B) (hc : 0 < C) (hh : 0 < h) (h1 : h ≤ 1)
    (h2 : h*(B+C) ≤ m/2) (he : |Y-(y+h*f)| ≤ C*h^2) :
    |log Y - log y - h*f/y| ≤ (C/m+(B+C)^2/(m/2*m))*h^2 := by
  have yp := hm.trans_le hy
  have d : |Y-y| ≤ h*(B+C) := by
    rw [abs_le] at he hf ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hf.1 hh.le,
      mul_le_mul_of_nonneg_left hf.2 hh.le,mul_nonneg (mul_pos hc hh).le (sub_nonneg.mpr h1)]
  have a : m/2 ≤ Y := by linarith [(abs_le.mp d).1]
  have b : 0 < Y := by linarith
  have u := log_le_sub_one_of_pos (div_pos b yp)
  have v := log_le_sub_one_of_pos (div_pos yp b)
  rw [log_div b.ne' yp.ne'] at u
  rw [log_div yp.ne' b.ne'] at v
  have w : (Y-y)^2/(Y*y) ≤ (B+C)^2/(m/2*m)*h^2 := by
    rw [div_mul_eq_mul_div, mul_comm ((B+C)^2),← mul_pow]
    exact div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr (d.trans (le_abs_self _)))
      (by positivity) (mul_le_mul a hy hm.le b.le)
  have i : |(Y-(y+h*f))/y| ≤ C/m*h^2 := by
    rw [abs_div,abs_of_pos yp,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) he hm hy
  rw [show (Y-y)^2/(Y*y) = Y/y-1+(y/Y-1) by field_simp; ring] at w
  rw [show (Y-(y+h*f))/y = Y/y-1-h*f/y by field_simp; ring,abs_le] at i
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (div_nonneg (sq_nonneg (B+C)) (by positivity : 0 ≤ m/2*m)) (sq_nonneg h)]

def step (n : ℕ) := 1/√n
def base (q c : ℝ) (n : ℕ) := n*q+c*√n
def model (q c : ℝ) (n : ℕ) (s : ℝ) := g q c + step n*(adj q c + rate q c*s)

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem step_spec {n : ℕ} (hn : 0 < n) : 0 < step n ∧ step n ^ 2 * n = 1 := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  unfold step
  exact ⟨by positivity,by rw [div_pow,one_pow,sq_sqrt a.le,one_div,inv_mul_cancel₀ a.ne']⟩

theorem log_edge {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ x in 𝓝 c, ∀ n ≥ N,
      |log (F n q (base q x n))-g q x-step n*adj q x| ≤ C*step n^2 := by
  let z := fun x : ℝ => x/σ q
  let f := fun x => φ (z x)*Edge.K q (z x)/σ q
  let B := |f c|+1
  let m := Φ (z c)/2
  have hm : 0 < m := half_pos (Phi_mem _).1
  have cz : Continuous z := by unfold z; fun_prop
  have cf : Continuous f := ((phi_cont.comp cz).mul
    (show Continuous (fun x => Edge.K q (z x)) by unfold Edge.K; fun_prop)).div_const _
  obtain ⟨C,hC,h⟩ := Edge.edge hq (|z c|+1)
  have l : ∀ᶠ n in atTop, step n*(B+C) < m/2 :=
    (step_zero.mul_const (B+C)).eventually (gt_mem_nhds (by simpa using half_pos hm))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (l.and
    ((step_zero.eventually (gt_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0))))
  refine ⟨C/m+(B+C)^2/(m/2*m),by positivity,N,?_⟩
  filter_upwards [cz.abs.continuousAt (x := c) |>.eventually
    (gt_mem_nhds (lt_add_one _)),cf.abs.continuousAt (x := c) |>.eventually
    (gt_mem_nhds (lt_add_one _)), (Phi_cont.comp cz).continuousAt (x := c) |>.eventually
    (lt_mem_nhds (half_lt_self (Phi_mem _).1))] with x hx hy hz
  intro n hn
  obtain ⟨e,u,v,w⟩ := hN n hn
  obtain ⟨a,b⟩ := step_spec w
  have E := e (z x) hx.le
  have s := sigma_pos hq
  rw [show (n:ℝ)*q+σ q*√n*z x = base q x n by unfold base z; field_simp,
    show φ (z x)/(σ q*√n)*Edge.K q (z x) = step n*f x by
      unfold step f; simp only [div_eq_mul_inv,mul_inv]; ring,
    show C/n = C*step n^2 by rw [eq_comm,← mul_div_cancel_right₀ (C*step n^2)
      (by positivity : (n:ℝ) ≠ 0),mul_assoc,b,mul_one]] at E
  rw [show step n*adj q x = step n*f x/Φ (z x) by
    unfold adj rate f z; simp only [div_eq_mul_inv]; ring]
  exact log_error hm hz.le hy.le hC a v.le u.le E
end Critical.Corr
