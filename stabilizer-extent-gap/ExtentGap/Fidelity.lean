module
public import ExtentGap.Tail
public import Mathlib.Tactic.FieldSimp

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n : ℕ}

theorem pairing_scale {α : Type} [Fintype α] (y s : α → ℂ) (b : ℝ) :
    pairing (fun x => (b : ℂ) * y x) s = b * pairing y s := by
  simp [pairing, Finset.mul_sum, mul_left_comm, mul_comm]

theorem fidelity (v : Bits n → ℂ) (hv : pairing v v = 1) :
    ∃ s, Stabilizer add s ∧ (n:ℝ) / (96 * 2^n) ≤ ‖pairing v s‖ ^ 2 := by
  by_cases hn : n = 0
  · exact ⟨_, basis_stabilizer bits_op (fun _ => false), by simp [hn]⟩
  by_contra! h
  let b := Real.sqrt ((n:ℝ) / (96 * 2^n))
  have hb : 0 < b := by unfold b; positivity
  have hy : feasible add (fun x => ((b⁻¹:ℝ) : ℂ) * v x) := by
    intro s hs
    rw [pairing_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
    exact (Real.le_sqrt_of_sq_le (h s hs).le)
  have hh := dual_mass hy
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb),
    mul_pow, ← mul_sum, unit_sq hv, mul_one, inv_pow] at hh
  have he : b^2 = (n:ℝ) / (96 * 2^n) := Real.sq_sqrt (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), he] at hh
  field_simp at hh
  linarith

def encode {m : ℕ} (u : Bits n → Bits m → ℂ) (s : Bits n → ℂ) (x : Bits m) :=
  ∑ i, s i * u i x

def Encoder {m : ℕ} (u : Bits n → Bits m → ℂ) :=
  ∀ s, Stabilizer add s → ∃ (c : ℂ) (t : Bits m → ℂ), ‖c‖ = 1 ∧ Stabilizer add t ∧
    ∀ x, encode u s x = c * t x

def restrictDual {m : ℕ} (u : Bits n → Bits m → ℂ) (y : Bits m → ℂ) (i : Bits n) :=
  star (pairing y (u i))

theorem restrict_feasible {m : ℕ} {u : Bits n → Bits m → ℂ} (hu : Encoder u)
    {y : Bits m → ℂ} (hy : feasible add y) : feasible add (restrictDual u y) := by
  intro s hs
  have he : pairing (restrictDual u y) s = pairing y (encode u s) := by
    simp only [pairing, restrictDual, star_star, encode, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  rw [he]
  obtain ⟨c,t,hc,ht,h⟩ := hu s hs
  have hg : pairing y (encode u s) = c * pairing y t := by
    simp only [pairing,h,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  rw [hg,norm_mul,hc,one_mul]
  exact hy t ht

theorem encoded_mass {m : ℕ} {u : Bits n → Bits m → ℂ} (hu : Encoder u)
    {y : Bits m → ℂ} (hy : feasible add y) :
    ((n:ℝ)+1) * ∑ i, ‖pairing y (u i)‖^2 ≤ 49 * 2^n := by
  have h := restrict_feasible hu hy
  have ha := dual_mass h
  have hb : ∑ i, ‖restrictDual u y i‖^2 ≤ 2^n := by
    apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (feasible_coord bits_op h i) 2)).trans
    simp [Bits]
  simp only [restrictDual,norm_star] at ha hb
  linarith

end ExtentGap
