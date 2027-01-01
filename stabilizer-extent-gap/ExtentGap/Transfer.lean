module
public import ExtentGap.Dual
public import ExtentGap.Gap

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap
variable {α : Type} [Fintype α] {op : α → α → α}

def feasible (op : α → α → α) (y : α → ℂ) :=
  ∀ s, Stabilizer op s → ‖pairing y s‖ ≤ 1

theorem norming_vector (hop : ∀ x, op (op x x) x = x) (v : α → ℂ) :
    ∃ y, feasible op y ∧ pairing y v = (atomic op v : ℂ) := by
  obtain ⟨g,hg,h⟩ := norming hop v
  let y := fun x => star (g (basisState x))
  have hy (u : α → ℂ) : pairing y u = g u := by
    have hu : ∑ x, u x • basisState x = u := by
      funext i
      simp [Finset.sum_apply, basisState]
    calc
      _ = g (∑ x, u x • basisState x) := by simp [pairing, y, mul_comm]
      _ = _ := congrArg g hu
  exact ⟨y, fun s hs => (hy s).symm ▸ h s hs, (hy v).trans hg⟩

theorem dual_bound (hop : ∀ x, op (op x x) x = x) {y : α → ℂ} {b : ℝ}
    (hp : 0 < b) (hb : ∀ s, Stabilizer op s → ‖pairing y s‖ ≤ b) (v : α → ℂ) :
    ‖pairing y v‖ ≤ atomic op v * b :=
  (div_le_iff₀ hp).mp (le_csInf (costs_nonempty hop v)
    fun _ hr => (div_le_iff₀ hp).mpr (test_bound hb hr))

theorem feasible_coord (hop : ∀ x, op (op x x) x = x) {y : α → ℂ}
    (hy : feasible op y) (x : α) : ‖y x‖ ≤ 1 := by
  simpa [pairing, basisState] using hy _ (basis_stabilizer hop x)

variable {m n : ℕ}

theorem tensor_pairing (u y : Bits m → ℂ) (v z : Bits n → ℂ) :
    pairing (tensor y z) (tensor u v) = pairing y u * pairing z v := by
  simp only [pairing, Fintype.sum_prod_type, tensor, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

def productBound (m n : ℕ) (b : ℝ) :=
  ∀ (y : Bits m → ℂ) (z : Bits n → ℂ), feasible add y → feasible add z →
    ∀ s, Stabilizer pairAdd s → ‖pairing (tensor y z) s‖ ≤ b

theorem ratio_transfer {b : ℝ} (hp : 0 < b) (hb : productBound m n b)
    (u : Bits m → ℂ) (v : Bits n → ℂ) : ratio u v ≤ b^2 := by
  obtain ⟨y,hy,hu⟩ := norming_vector bits_op u
  obtain ⟨z,hz,hv⟩ := norming_vector bits_op v
  have h := dual_bound pair_op hp (hb y z hy hz) (tensor u v)
  rw [tensor_pairing, hu, hv, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (atomic_nonneg bits_op u),
    abs_of_nonneg (atomic_nonneg bits_op v)] at h
  have h2 := pow_le_pow_left₀ (mul_nonneg (atomic_nonneg bits_op u)
    (atomic_nonneg bits_op v)) h 2
  rw [mul_pow, mul_pow, mul_comm _ (b^2)] at h2
  unfold ratio
  by_cases hd : extent pairAdd (tensor u v) = 0
  · rw [hd, div_zero]
    positivity
  exact (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hd))).mpr h2

theorem gap_transfer {b : ℝ} (hp : 0 < b) (hb : productBound n n b) : gap n ≤ b^2 := by
  apply csSup_le ⟨1, one_mem _ _⟩
  rintro _ ⟨u,v,_,_,rfl⟩
  exact ratio_transfer hp hb u v

end ExtentGap
