module

public import TailMany

@[expose] public section

/-! Finite-range version of the higher intersection calculation in
the finite checker, untransferred(). -/
open Set Real
noncomputable section
namespace TwoColours.Cells

variable {r : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices} {v : ℝ}

def factor (C : Clock r) (v : ℝ) := max 1 (C.h v / (3*v*(1-eta C v)))

lemma factor_ok (hv : v ∈ Ioo (0:ℝ) 1) (hy : eta C v < 1) :
    1 ≤ 3*(1-theta C v)*factor C v := by
  have ht := (theta_mem hv hy).2
  have h0 := hv.1
  have he := Tail.theta_cancel (C := C) hv
  have ha := sub_pos.mpr hy
  calc
    (1:ℝ) = 3*(1-theta C v)*(C.h v/(3*v*(1-eta C v))) := by
      have he' : (1-theta C v)*C.h v = (1-eta C v)*v := by
        rw [← mul_div_assoc,div_eq_iff h0.ne'] at he; exact he
      field_simp; linarith only [he']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)

lemma widen_bound (hr : 5 ≤ r) (h : Shape C R z) (hv : v ∈ Ioo (0:ℝ) 1)
    {k : ℕ} (hu : k ≤ r-1)
    (hz : z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ))) :
    widen C z k v^(r-1-2) ≤ 11/4 := by
  let N := r-1-2
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by unfold N; omega)
  have hq := sub_pos.mpr hv.2
  have ha : (1-C.h v)/(1-v) = 1-eta C v := by
    unfold eta
    field_simp
    ring
  have hb : widen C z k v ≤ 1+1/(N:ℝ) := by
    unfold widen
    refine (add_le_add_right (div_le_div_of_nonneg_right hz hq.le) _).trans ?_
    rw [mul_div_right_comm,ha]
    nlinarith [mul_nonneg (eta_nn C hv) (show 0 ≤ 1/(N:ℝ) by positivity)]
  calc
    _ ≤ exp (1/(N:ℝ))^N := pow_le_pow_left₀ (zero_le_one.trans (h.widen_ge hu hv))
      (hb.trans (by linarith [add_one_le_exp (1/(N:ℝ))])) N
    _ = exp 1 := by rw [← exp_natCast_mul,mul_one_div,div_self hn.ne']
    _ ≤ _ := by linarith [exp_one_lt_d9]


/-- Smajor v bounds the suffix maximum of R(p) η(p) (1-p)².
The charge vanishes beyond the end E of the strip. -/
theorem many (hr : 5 ≤ r) (h : Shape C R z) {m dh : ℝ → ℝ}
    {δ X Y E : ℝ} (hd : δ ∈ Ico (0:ℝ) 1)
    (cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (Smajor : ℝ → ℝ)
    (suf : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ p ∈ Ioo (0:ℝ) 1, v ≤ p →
      R p * eta C p * (1-p)^2 ≤ Smajor v)
    (early : ∀ v ∈ Ioo (0:ℝ) 1, v < E →
      2*(scaleB C m 2 v * factor C v) *
        (eta C v*(1+((r:ℝ)-2)*eta C v/2)+dh v*(Smajor v/(1-v)^2)) ≤ X)
    (late : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ratio C v * R v * theta C v^2 * (11/4) ≤ Y)
    (cut : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ k, 2 ≤ k → k ≤ r-1 →
      z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ)))
    (total : (1+Real.sqrt (((r-1-2:ℕ):ℝ)*δ/(1-δ)))*(X+Y) ≤ 127/128) :
    ManyTest C R z dh m δ X Y := by
  refine ⟨hd,cap,hx,hy,?_,?_,total⟩
  · intro v hv p hp hvp
    have hf := factor_ok hv ((cap v hv).trans_lt hd.2)
    rcases lt_or_ge v E with hvE|hvE
    · refine ⟨Smajor v/(1-v)^2,factor C v,?_,le_max_left _ _,hf,?_⟩
      · rw [div_pow,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (suf v hv hvE p hp hvp) (sq_nonneg _)
      rw [mul_assoc 2,show 1-eta C v+r*eta C v/2 = 1+((r:ℝ)-2)*eta C v/2 by ring]
      exact early v hv hvE
    refine ⟨0,factor C v,?_,le_max_left _ _,hf,?_⟩
    · rw [(stop p hp (hvE.trans hvp)).2,zero_mul,zero_mul]
    rw [show eta C v = 0 by simp [eta,(stop v hv hvE).1]]
    simpa using hx
  · intro k hk hu p hp
    rcases lt_or_ge p E with hpE|hpE
    · exact (mul_le_mul_of_nonneg_left (widen_bound hr h hp hu (cut p hp hpE k hk hu))
        (mul_nonneg (mul_nonneg (ratio_nn C hp) (h.nn _ hp)) (sq_nonneg _))).trans (late p hp hpE)
    rw [(stop p hp hpE).2,mul_zero,zero_mul,zero_mul]
    exact hy

end TwoColours.Cells
