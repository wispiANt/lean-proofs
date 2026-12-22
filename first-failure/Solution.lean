module
public import FirstFailure.Layer

public section

/-! Original extension for the classical Frankl–Wang block models. -/
namespace FirstFailure

theorem prescribed (h : ℕ) (hh : 2 ≤ h) :
    ∃ (r t : ℕ) (p : ℚ), 3 ≤ r ∧ 1 ≤ t ∧ 0 < p ∧ p < 1 - 1/(r : ℚ) ∧
      0 < (r : ℝ)*(1-(p : ℝ))-1 ∧
      W r t 0 p = (p : ℝ)^t ∧
      (∀ s : ℕ, 1 ≤ s → s < h → W r t s p < W r t 0 p) ∧
      W r t 0 p < W r t h p ∧
      (∀ M : ℕ, ∃ n k : ℕ, M ≤ n ∧ p.den ∣ n ∧ k ≤ n ∧ (k : ℚ) = p*n) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n → (k : ℚ) = p*n → Layer h r t p n k := by
  obtain ⟨r,t,p,hr,ht,hp,hb,hw⟩ := productWitness hh
  have hr' : (0 : ℝ) < r := by positivity
  have hb' : (p : ℝ) < 1-1/(r : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast at h
    exact h
  have hp' : p < 1 := hb.trans (sub_lt_self _ (by positivity))
  have hc : 0 < (r : ℝ)*(1-(p : ℝ))-1 := by
    have h : 1/(r : ℝ) < 1-p := by linarith
    linarith [(div_lt_iff₀ hr').mp h]
  exact ⟨r,t,p,hr,ht,hp,hb,hc,by simp [W],hw.1,hw.2,unbounded hp hp',
    eventualLayer hr (by exact_mod_cast hp) (by exact_mod_cast hp') hc hw⟩

end FirstFailure
