module
public import ExtentGap.Fidelity

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {m n r : ℕ}

def linked (u : Bits r → Bits m → ℂ) (v : Bits r → Bits n → ℂ)
    (p : Bits m × Bits n) := (scale r : ℂ) * ∑ i, tensor (u i) (v i) p

def EncodedForm (m n : ℕ) :=
  ∀ s : Bits m × Bits n → ℂ, Stabilizer pairAdd s →
    ∃ (r : ℕ) (u : Bits r → Bits m → ℂ) (v : Bits r → Bits n → ℂ),
    r ≤ min m n ∧ Encoder u ∧ Encoder v ∧ s = linked u v

theorem linked_pairing (u : Bits r → Bits m → ℂ) (v : Bits r → Bits n → ℂ)
    (y : Bits m → ℂ) (z : Bits n → ℂ) :
    pairing (tensor y z) (linked u v) =
      (scale r : ℂ) * ∑ i, pairing y (u i) * pairing z (v i) := by
  simp_rw [← tensor_pairing]
  unfold pairing linked
  rw [sum_comm (s := (univ : Finset (Bits r)))]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

theorem linked_bound {u : Bits r → Bits m → ℂ} {v : Bits r → Bits n → ℂ}
    (hu : Encoder u) (hv : Encoder v) {y : Bits m → ℂ} {z : Bits n → ℂ}
    (hy : feasible add y) (hz : feasible add z) :
    ((r:ℝ)+1)^2 * ‖pairing (tensor y z) (linked u v)‖^2 ≤ 49^2 * 2^r := by
  let a := fun i => ‖pairing y (u i)‖
  let b := fun i => ‖pairing z (v i)‖
  have hh : ‖∑ i, pairing y (u i) * pairing z (v i)‖^2 ≤
      (∑ i, a i ^ 2) * ∑ i, b i ^ 2 := by
    apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ a b)
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans_eq (by simp [a,b])
  have hscale : ‖(scale r : ℂ)‖^2 = ((2:ℝ)^r)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, scale, inv_pow,
      Real.sq_sqrt (by positivity)]
  rw [linked_pairing, norm_mul, mul_pow, hscale, mul_left_comm, inv_mul_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
  rw [sq, mul_mul_mul_comm]
  have h1 := encoded_mass hu hy
  have h2 := encoded_mass hv hz
  refine (mul_le_mul h1 h2 (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  ring

theorem growth (d : ℕ) : ((d:ℝ)+1)^2 ≤ 4 * 2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ (2:ℝ) d]
    by_cases h : d < 2
    · have h' : d = 0 ∨ d = 1 := by omega
      rcases h' with rfl|rfl <;> norm_num
    have hd : (2:ℝ) ≤ d := by exact_mod_cast le_of_not_gt h
    nlinarith

theorem growth_le {k : ℕ} (hr : r ≤ k) :
    ((k:ℝ)+1)^2 * 2^r ≤ 4 * 2^k * ((r:ℝ)+1)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.cast_add, pow_add]
  have hh : ((r:ℝ)+d+1)^2 ≤ ((r:ℝ)+1)^2 * (4 * 2^d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (growth d) (sq_nonneg _))
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [(by positivity : (0:ℝ) ≤ r * (d:ℝ))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^r)).trans_eq
  ring

def bound (k : ℕ) := (4 * 49^2 * 2^k : ℝ) / ((k:ℝ)+1)^2

theorem encoded_bound (hf : EncodedForm m n) :
    productBound m n (Real.sqrt (bound (min m n))) := by
  intro y z hy hz s hs
  obtain ⟨r,u,v,hr,hu,hv,rfl⟩ := hf s hs
  apply Real.le_sqrt_of_sq_le
  unfold bound
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((r:ℝ)+1)^2)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (linked_bound hu hv hy hz) (sq_nonneg _)).trans ?_
  have h := mul_le_mul_of_nonneg_left (growth_le hr) (by positivity : (0:ℝ) ≤ 49^2)
  linarith

theorem ratio_upper (hf : EncodedForm m n) (u : Bits m → ℂ) (v : Bits n → ℂ) :
    ratio u v ≤ bound (min m n) :=
  (ratio_transfer (by unfold bound; positivity) (encoded_bound hf) u v).trans_eq
    (Real.sq_sqrt (by unfold bound; positivity))

theorem gap_upper (hf : EncodedForm n n) : gap n ≤ bound n := by
  apply csSup_le ⟨1, one_mem _ _⟩
  rintro _ ⟨u,v,_,_,rfl⟩
  simpa using ratio_upper hf u v

end ExtentGap
