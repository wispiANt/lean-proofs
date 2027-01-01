module
public import ExtentGap.Overlap
public import ExtentGap.Limits

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap

def tensor {m n} (u : Bits m → ℂ) (v : Bits n → ℂ) (p : Bits m × Bits n) :=
  u p.1 * v p.2

def ratio {m n} (u : Bits m → ℂ) (v : Bits n → ℂ) :=
  extent add u * extent add v / extent pairAdd (tensor u v)

def ratios (m n : ℕ) : Set ℝ :=
  {r | ∃ (u : Bits m → ℂ) (v : Bits n → ℂ),
    pairing u u = 1 ∧ pairing v v = 1 ∧ r = ratio u v}

def gap (n : ℕ) := sSup (ratios n n)

theorem basis_unit {n} (x : Bits n) : pairing (basisState x) (basisState x) = 1 := by
  simp [pairing, basisState]

theorem pair_op {m n} (x : Bits m × Bits n) : pairAdd (pairAdd x x) x = x :=
  Prod.ext (bits_op _) (bits_op _)

theorem basis_ratio {m n} (x : Bits m) (y : Bits n) :
    ratio (basisState x) (basisState y) = 1 := by
  have h : tensor (basisState x) (basisState y) = basisState (x,y) := by
    funext p
    simp [tensor, basisState, Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  simp [ratio, h, basis_extent bits_op, basis_extent pair_op]

theorem one_mem (m n : ℕ) : 1 ∈ ratios m n :=
  ⟨basisState (fun _ => false), basisState (fun _ => false),
   basis_unit _, basis_unit _, (basis_ratio _ _).symm⟩

theorem basis_upper {n} (u : Bits n → ℂ) (x : Bits n) (hx : ∀ y, ‖u y‖ ≤ ‖u x‖) :
    extent add u ≤ (2 ^ n * ‖u x‖) ^ 2 := by
  let e := (Fintype.equivFin (Bits n)).symm
  have hc : (∑ y, ‖u y‖) ∈ costs add u := by
    refine ⟨_, fun i => basisState (e i), fun i => u (e i),
      fun _ => basis_stabilizer bits_op _, ?_, (Equiv.sum_comp e (fun y => ‖u y‖)).symm⟩
    intro p
    rw [Equiv.sum_comp e (fun y => u y * basisState y p)]
    simp [basisState]
  apply (cost_bound hc).trans
  apply pow_le_pow_left₀ (cost_nonneg hc)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hx y)).trans
  simp [Bits]

theorem bounded (m n : ℕ) : BddAbove (ratios m n) := by
  use ((2 : ℝ) ^ m * 2 ^ n) ^ 2
  rintro _ ⟨u,v,_,_,rfl⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have h : ‖u x‖ * ‖v y‖ ≤ sInf (costs pairAdd (tensor u v)) := by
    apply le_csInf (costs_nonempty pair_op _)
    rintro _ ⟨_,s,c,hs,he,rfl⟩
    rw [← norm_mul, show u x * v y = tensor u v (x,y) from rfl, he]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (coordinate_bound (hs i) _))
  unfold ratio
  by_cases hz : extent pairAdd (tensor u v) = 0
  · rw [hz, div_zero]
    positivity
  apply (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz))).mpr
  refine (mul_le_mul (basis_upper u x fun i => hx i (Finset.mem_univ i))
    (basis_upper v y fun i => hy i (Finset.mem_univ i)) (sq_nonneg _) (sq_nonneg _)).trans ?_
  rw [← mul_pow, mul_mul_mul_comm, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (sq_nonneg _)

theorem gap_ge_one (n : ℕ) : 1 ≤ gap n := le_csSup (bounded n n) (one_mem n n)

theorem gap_lower {n} {f : Bits n → Bool} (hf : Cubic f) {b : ℝ} (hp : 0 < b)
    (hb : ∀ s, Stabilizer add s → ‖pairing (wave f) s‖ ≤ b) :
    (1 / b) ^ 4 / 2 ^ n ≤ gap n := by
  apply (cubic_ratio hf hp hb).trans
  apply le_csSup (bounded n n)
  exact ⟨wave f, wave f, wave_unit _, wave_unit _, by rw [sq]; rfl⟩

end ExtentGap
