module
public import Critical.Edge
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.Corr
variable {q : ℝ}

def g (q x : ℝ) := log (Φ (x/σ q))
def rate (q x : ℝ) := φ (x/σ q) / Φ (x/σ q) / σ q
def adj (q x : ℝ) := rate q x * Edge.K q (x/σ q)

theorem g_deriv (q x : ℝ) : HasDerivAt (g q) (rate q x) x := by
  convert ((Phi_deriv (x/σ q)).log (Phi_mem _).1.ne').comp x
    ((hasDerivAt_id' x).div_const (σ q)) using 1
  · rfl
  simp [rate,div_eq_mul_inv]

theorem rate_neg (hq : q ∈ Set.Ioo (0:ℝ) 1) (x : ℝ) :
    ∃ a : ℝ, a < 0 ∧ HasDerivAt (rate q) a x := by
  let z := x/σ q
  have d := (phi_deriv z).div (Phi_deriv z) (Phi_mem z).1.ne'
  have h := (d.comp x ((hasDerivAt_id' x).div_const (σ q))).div_const (σ q)
  refine ⟨_,?_,h⟩
  apply div_neg_of_neg_of_pos _ (sigma_pos hq)
  apply mul_neg_of_neg_of_pos _ (one_div_pos.mpr (sigma_pos hq))
  exact div_neg_of_neg_of_pos (by linarith [mul_pos (phi_pos z) (mills z)])
    (sq_pos_of_pos (Phi_mem z).1)

theorem quadratic (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ᶠ x in 𝓝 c,
      -A*(x-c)^2 ≤ g q x-g q c-rate q c*(x-c) ∧
      g q x-g q c-rate q c*(x-c) ≤ -b*(x-c)^2 := by
  obtain ⟨a,ha,d⟩ := rate_neg hq c
  let H := fun k x : ℝ => g q x-rate q c*(x-c)+k*(x-c)^2
  have aux (k : ℝ) : deriv (deriv (H k)) c = a+2*k ∧ deriv (H k) c = 0 ∧
      ContinuousAt (H k) c := by
    have e (x : ℝ) : HasDerivAt (H k) (rate q x-rate q c+2*k*(x-c)) x := by
      have u := (hasDerivAt_id' x).sub_const c
      convert ((g_deriv q x).sub (u.const_mul (rate q c))).add ((u.pow 2).const_mul k) using 1
      simp; ring
    refine ⟨?_,by simp [(e c).deriv],(e c).continuousAt⟩
    rw [show deriv (H k) = fun x => rate q x-rate q c+2*k*(x-c) from funext fun x => (e x).deriv]
    simpa using! ((d.sub_const (rate q c)).add
      (((hasDerivAt_id' c).sub_const c).const_mul (2*k))).deriv
  obtain ⟨e,f,h⟩ := aux (-a)
  obtain ⟨i,j,l⟩ := aux (-a/4)
  have u := isLocalMin_of_deriv_deriv_pos (by rw [e]; linarith) f h
  have v := isLocalMax_of_deriv_deriv_neg (by rw [i]; linarith) j l
  refine ⟨-a/4,-a,by linarith,by linarith,?_⟩
  filter_upwards [u,v] with x hx hy
  change H (-a) c ≤ H (-a) x at hx
  change H (-a/4) x ≤ H (-a/4) c at hy
  unfold H at *
  constructor <;> linarith

theorem adj_lip (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in 𝓝 c, |adj q x-adj q c| ≤ L*|x-c| := by
  obtain ⟨_,_,d⟩ := rate_neg hq c
  have e : DifferentiableAt ℝ (adj q) c :=
    d.differentiableAt.mul (show DifferentiableAt ℝ (fun x => Edge.K q (x/σ q)) c by
      unfold Edge.K; fun_prop)
  obtain ⟨L,hL,l⟩ := e.hasDerivAt.isBigO_sub.exists_pos
  exact ⟨L,hL,by simpa [Real.norm_eq_abs] using l.bound⟩
end Critical.Corr
