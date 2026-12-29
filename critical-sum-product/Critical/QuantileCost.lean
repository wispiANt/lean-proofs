module
public import Critical.NormalTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology
namespace Critical.TwoRow
variable {r : ℕ} {p x : Fin r → ℝ} {i j : Fin r} {α ε δ a b : ℝ}

def β (ε : ℝ) := √(ε*scale ε)

theorem scale_order (h : 0 < δ) (u : δ ≤ √ε) (y : 0 < ε) :
    scale ε ≤ 2*scale δ := by
  have a := log_le_log (pow_pos h 2) ((le_sqrt h.le y.le).mp u)
  rw [log_pow] at a
  unfold scale; push_cast at a; linarith

theorem sigma_diff (ha : 0 < α) (e : b = 1-a+ε)
    (u : a ∈ Set.Ioo (0:ℝ) 1) (v : b ∈ Set.Ioo (0:ℝ) 1)
    (l : α ≤ 1-a) (h : 1-a ≤ 1/2) (z : 0 < ε) :
    |σ a-σ b| ≤ ε/α := by
  have f : α ≤ σ a := by
    apply le_of_sq_le_sq _ (sigma_pos u).le
    rw [sigma_sq u]
    nlinarith
  have c : α ≤ σ a+σ b := by linarith [sigma_pos v]
  rw [le_div_iff₀ ha]
  apply le_trans (mul_le_mul_of_nonneg_left c (abs_nonneg _))
  rw [← abs_of_pos (ha.trans_le c),← abs_mul,mul_comm,← sq_sub_sq,sigma_sq u,sigma_sq v,abs_le]
  rw [e]
  rw [e] at v
  constructor <;> nlinarith [u.1,v.2]

theorem large_quantile (hd : 0 < δ) (l : 6 ≤ scale δ)
    (h : a ∈ Set.Ioo (0:ℝ) 1) (w : 1-δ ≤ a) (v : δ ≤ 1/2) :
    √(scale δ)/2 ≤ Function.invFun Φ a := by
  let y := Function.invFun Φ a
  have u : 0 ≤ y := Phi_strict.le_iff_le.mp (by
    rw [Phi_half,show Φ y = a from Phi_inv h]; linarith)
  have g : Φ (-y) ≤ δ := by linarith [Phi_symm y,show Φ y = a from Phi_inv h]
  have e := log_le_log (Phi_mem _).1 g
  have z := tail_lower (neg_nonpos.mpr u)
  change _ ≤ y
  rw [div_le_iff₀ (by norm_num),sqrt_le_iff]
  unfold scale at *
  exact ⟨by positivity,by nlinarith⟩

theorem extra_quantiles (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (b : ε ≤ 1/2) (hd : 0 < δ) (l : 6 ≤ scale δ) (v : δ ≤ 1/2)
    (hx : ∀ m, x m ∈ Set.Ioo (0:ℝ) 1) (w : ∀ m ∈ One.rest i j, 1-δ ≤ x m) :
    √ε*√(scale δ)/4 ≤ ∑ m ∈ One.rest i j, quant p x m := by
  let S := One.rest i j
  have y : (∑ m ∈ S, (1-p m)) = ε := by
    have f := (One.rest_sum ne (fun m => 1-p m)).trans hp.critical
    unfold S; linarith
  have z : √ε ≤ 2*∑ m ∈ S, σ (p m) := by
    have g : ∑ m ∈ S, (1-p m) ≤ ∑ m ∈ S, 4*σ (p m)^2 := by
      apply sum_le_sum
      intro m hm
      have d := (single_le_sum (f := fun a => 1-p a) (fun a _ => (hp.omit a).1.le) hm).trans
        (y.le.trans b)
      rw [sigma_sq (hp.valid m)]
      nlinarith [(hp.omit m).1]
    rw [y,← mul_sum] at g
    rw [sqrt_le_iff]
    have u := sum_nonneg (s := S) (fun m _ => (sigma_pos (hp.valid m)).le)
    exact ⟨by positivity,by linarith [sum_sq_le_sq_sum_of_nonneg (s := S) (fun m _ => (sigma_pos (hp.valid m)).le)]⟩
  calc
    _ ≤ (∑ m ∈ S, σ (p m))*(√(scale δ)/2) := by
      linarith only [mul_le_mul_of_nonneg_right z (sqrt_nonneg (scale δ))]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
        (large_quantile hd l (hx m) (w m hm) v) (sigma_pos (hp.valid m)).le
end Critical.TwoRow
