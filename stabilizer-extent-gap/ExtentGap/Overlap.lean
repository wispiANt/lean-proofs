module
public import ExtentGap.Sanity

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap
variable {α : Type} [Fintype α] {op : α → α → α}

def pairing (v w : α → ℂ) := ∑ x, star (v x) * w x

theorem wave_unit {n} (f : Bits n → Bool) : pairing (wave f) (wave f) = 1 := by
  have h (x : Bits n) : star (wave f x) * wave f x = (↑(scale n) : ℂ)^2 := by
    unfold wave
    cases f x <;> simp [phase, sign, sq]
  unfold pairing
  simp_rw [h]
  simp [Bits, scale, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n)]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))

theorem test_bound {v w : α → ℂ} {b : ℝ}
    (hb : ∀ s, Stabilizer op s → ‖pairing w s‖ ≤ b)
    {r : ℝ} (hr : r ∈ costs op v) : ‖pairing w v‖ ≤ r * b := by
  obtain ⟨k,s,c,hs,he,rfl⟩ := hr
  have h : pairing w v = ∑ i, c i * pairing w (s i) := by
    unfold pairing
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      mul_left_comm _ _ _
  rw [h, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (hs i)) (norm_nonneg _))

theorem costs_nonempty (hop : ∀ x, op (op x x) x = x) (v : α → ℂ) :
    (costs op v).Nonempty := by
  let e := (Fintype.equivFin α).symm
  refine ⟨_, _, fun i => basisState (e i), fun i => v (e i),
    fun i => basis_stabilizer hop _, ?_, rfl⟩
  intro p
  rw [Equiv.sum_comp e (fun x => v x * basisState x p)]
  simp [basisState]

theorem extent_lower (hop : ∀ x, op (op x x) x = x)
    {v : α → ℂ} (hv : pairing v v = 1) {b : ℝ} (hp : 0 < b)
    (hb : ∀ s, Stabilizer op s → ‖pairing v s‖ ≤ b) :
    (1 / b) ^ 2 ≤ extent op v := by
  apply pow_le_pow_left₀ (by positivity)
  apply le_csInf (costs_nonempty hop v)
  intro r hr
  apply (div_le_iff₀ hp).mpr
  simpa [hv] using test_bound hb hr

theorem bits_op {n} (x : Bits n) : add (add x x) x = x := by
  funext i
  simp [add]

theorem extent_pos (hop : ∀ x, op (op x x) x = x)
    {v : α → ℂ} {x : α} (hx : v x ≠ 0) : 0 < extent op v := by
  apply pow_pos
  refine lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_csInf (costs_nonempty hop v) ?_)
  rintro _ ⟨_,s,c,hs,he,rfl⟩
  rw [he]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coordinate_bound (hs i) x))

theorem cubic_ratio {n} {f : Bits n → Bool} (hf : Cubic f) {b : ℝ} (hp : 0 < b)
    (hb : ∀ s, Stabilizer add s → ‖pairing (wave f) s‖ ≤ b) :
    (1 / b) ^ 4 / 2 ^ n ≤ extent add (wave f) ^ 2 / extent pairAdd (joint f) := by
  have ht : ∀ p : Bits n × Bits n, pairAdd (pairAdd p p) p = p :=
    fun _ => Prod.ext (bits_op _) (bits_op _)
  let z : Bits n := fun _ => false
  have hz : wave f z ≠ 0 := by
    have hs : 0 < scale n := by unfold scale; positivity
    unfold wave
    cases f z <;> simp [phase, sign, hs.ne']
  have hj : 0 < extent pairAdd (joint f) :=
    extent_pos ht (x := (z,z)) (mul_ne_zero hz hz)
  apply div_le_div₀ (sq_nonneg _) _ hj (joint_extent hf)
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (extent_lower bits_op (wave_unit f) hp hb) _

theorem stabilizer_unit {s : α → ℂ} (hs : Stabilizer op s) : pairing s s = 1 := by
  obtain ⟨k,e,l,q,ha,_,_,he,hz⟩ := hs
  refine Eq.trans ?_ (wave_unit q)
  symm
  apply Fintype.sum_of_injective e (fun _ _ => ha.1 _ _)
  · intro i hi
    simp [hz i hi]
  · intro i
    rw [he]
    cases l i <;> simp [wave, mul_assoc, mul_left_comm, mul_comm, Complex.conj_I]
    rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem orthogonal {n} (f : Bits n → Bool) {a b : Bits n} (h : a ≠ b) :
    pairing (atom f a) (atom f b) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨x,y⟩ _
  rcases mul_eq_zero.mp (disjoint f x y a b h) with ha | hb
  · simp [atom, ha]
  · simp [atom, hb]

theorem unit_sq {v : α → ℂ} (hv : pairing v v = 1) : ∑ x, ‖v x‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← hv]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rfl

theorem unit_extent {v : α → ℂ} (hop : ∀ x, op (op x x) x = x)
    (hv : pairing v v = 1) : 1 ≤ extent op v := by
  suffices h : ∀ s, Stabilizer op s → ‖pairing v s‖ ≤ 1 by
    simpa using extent_lower hop hv zero_lt_one h
  intro s hs
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul, norm_star]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖s i‖)
  rw [unit_sq hv, unit_sq (stabilizer_unit hs), one_mul] at h
  exact le_of_sq_le_sq (by simpa using h) zero_le_one

theorem atom_extent (hop : ∀ x, op (op x x) x = x) {s : α → ℂ}
    (hs : Stabilizer op s) : extent op s = 1 :=
  le_antisymm (by simpa using cost_bound (unit_cost hs)) (unit_extent hop (stabilizer_unit hs))

end ExtentGap
