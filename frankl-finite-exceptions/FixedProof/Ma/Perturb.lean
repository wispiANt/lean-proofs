module

public import FixedProof.Ma.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Ma, arXiv:2612.29659, (3.2): positive weights `v`, close to the completion numbers `wt`, for the exchange
argument. -/
open Finset Filter Topology
namespace Ma
variable {n d m : ℕ}

/-- Ma's `f_ε` -/
noncomputable def phi (ε : ℝ) (z : ℤ) : ℝ := if 0 < z then (z : ℝ) else ε ^ (1 - z).toNat

theorem phi_pos {ε : ℝ} (h : 0 < ε) (z : ℤ) : 0 < phi ε z := by
  unfold phi; split_ifs with hz
  · exact_mod_cast hz
  · positivity

theorem phi_mono {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) {y z : ℤ} (hyz : y ≤ z) : phi ε y ≤ phi ε z := by
  unfold phi
  split_ifs with h2 h3 h3
  · exact_mod_cast hyz
  · omega
  · exact (pow_le_one₀ h.le h1).trans (by exact_mod_cast h3)
  · exact pow_le_pow_of_le_one h.le h1 (by omega)

theorem phi_lim (z : ℤ) : Tendsto (fun ε => phi ε z) (𝓝 0) (𝓝 ((z.toNat : ℕ) : ℝ)) := by
  unfold phi
  split_ifs with h
  · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      have h2 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h.le
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h2
    rw [this]; exact tendsto_const_nhds
  · have h1 : z.toNat = 0 := by omega
    have h2 := (continuous_pow (M := ℝ) (1 - z).toNat).tendsto 0
    rw [zero_pow (by omega)] at h2
    simpa [h1] using h2

/-- the ratio `g(a)` of consecutive weights -/
noncomputable def gg (ε : ℝ) (q d a : ℕ) : ℝ := (1 + ε) * phi ε ((d : ℤ) - a) / phi ε ((q : ℤ) - d + a + 1)

noncomputable def vv (ε : ℝ) (q d a : ℕ) : ℝ :=
  if a ≤ d then ∏ i ∈ range (d - a), (gg ε q d (d - 1 - i))⁻¹ else ∏ i ∈ range (a - d), gg ε q d (d + i)

theorem gg_pos {ε : ℝ} (h : 0 < ε) (q d a : ℕ) : 0 < gg ε q d a := by
  have := phi_pos h ((d : ℤ) - a); have := phi_pos h ((q : ℤ) - d + a + 1)
  unfold gg; positivity

theorem vv_pos {ε : ℝ} (h : 0 < ε) (q d a : ℕ) : 0 < vv ε q d a := by
  unfold vv; split_ifs
  · exact prod_pos fun i _ => inv_pos.mpr (gg_pos h _ _ _)
  · exact prod_pos fun i _ => gg_pos h _ _ _

theorem vv_succ {ε : ℝ} (h : 0 < ε) (q d a : ℕ) : vv ε q d (a + 1) = gg ε q d a * vv ε q d a := by
  unfold vv
  rcases lt_trichotomy a d with h1 | rfl | h1
  · rw [ite_eq_left (show a + 1 ≤ d by omega), ite_eq_left h1.le, show d - a = (d - (a + 1)) + 1 by omega, prod_range_succ,
      show d - 1 - (d - (a + 1)) = a by omega]
    have := (gg_pos h q d a).ne'
    field_simp
  · rw [ite_eq_right (by omega), ite_eq_left le_rfl]; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show a + 1 - d = (a - d) + 1 by omega, prod_range_succ,
      show d + (a - d) = a by omega, mul_comm]

theorem gg_mul {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) {q d a c : ℕ} (hac : a + c + 1 + q ≤ 2 * d) :
    (1 + ε) ^ 2 ≤ gg ε q d a * gg ε q d c := by
  have a1 := phi_pos h ((q : ℤ) - d + a + 1)
  have a2 := phi_pos h ((q : ℤ) - d + c + 1)
  have b1 := phi_mono h h1 (show (q : ℤ) - d + a + 1 ≤ (d : ℤ) - c by omega)
  have b2 := phi_mono h h1 (show (q : ℤ) - d + c + 1 ≤ (d : ℤ) - a by omega)
  have b3 := mul_le_mul b1 b2 a2.le (a1.le.trans b1)
  unfold gg
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left b3 (sq_nonneg (1 + ε))]

theorem choose_prod (q j : ℕ) : ∏ i ∈ range j, (((q - i : ℕ) : ℝ) / ((i : ℝ) + 1)) = (q.choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih]
    have h := Nat.choose_succ_right_eq q j
    have h2 : ((q.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (q.choose j : ℝ) * ((q - j : ℕ) : ℝ) := by exact_mod_cast h
    rw [← mul_div_assoc, ← h2]; field_simp

theorem vv_lim (n d m a : ℕ) : Tendsto (fun ε => vv ε (n - m) d a) (𝓝 0) (𝓝 (wt n d m a : ℝ)) := by
  have one : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 1) := by
    have h : Continuous fun ε : ℝ => 1 + ε := by fun_prop
    have h2 := h.tendsto 0
    rwa [add_zero] at h2
  unfold vv wt
  split_ifs with h
  · rw [← choose_prod]
    refine tendsto_finsetProd _ fun i hi => ?_
    have hi := mem_range.mp hi
    unfold gg
    have e1 : (d : ℤ) - ((d - 1 - i : ℕ) : ℤ) = (i + 1 : ℕ) := by omega
    have e2 : ((n - m : ℕ) : ℤ) - d + ((d - 1 - i : ℕ) : ℤ) + 1 = ((n - m : ℕ) : ℤ) - i := by omega
    rw [e1, e2]
    have h1 := phi_lim ((i + 1 : ℕ) : ℤ)
    have h2 := phi_lim (((n - m : ℕ) : ℤ) - i)
    rw [show (((n - m : ℕ) : ℤ) - i).toNat = n - m - i by omega] at h2
    rw [Int.toNat_natCast] at h1
    have h3 := h2.div (one.mul h1) (by positivity)
    simp only [inv_div]
    rw [show ((n - m - i : ℕ) : ℝ) / ((i : ℝ) + 1) = ((n - m - i : ℕ) : ℝ) / (1 * ((i + 1 : ℕ) : ℝ)) by push_cast; ring]
    exact h3
  · have h0 : ∀ i ∈ range (a - d), Tendsto (fun ε => gg ε (n - m) d (d + i)) (𝓝 0) (𝓝 0) := by
      intro i _
      unfold gg
      have h1 := phi_lim ((d : ℤ) - (d + i : ℕ))
      have h2 := phi_lim (((n - m : ℕ) : ℤ) - d + ((d + i : ℕ) : ℤ) + 1)
      rw [show ((d : ℤ) - (d + i : ℕ)).toNat = 0 by omega] at h1
      rw [show (((n - m : ℕ) : ℤ) - d + ((d + i : ℕ) : ℤ) + 1).toNat = n - m + i + 1 by omega] at h2
      have h3 := (one.mul h1).div h2 (by positivity)
      rw [Nat.cast_zero, mul_zero, zero_div] at h3
      exact h3
    have := tendsto_finsetProd _ h0
    rwa [prod_const_zero_of (by omega)] at this
where
  prod_const_zero_of {j : ℕ} (hj : j ≠ 0) : ∏ _i ∈ range j, (0 : ℝ) = ((0 : ℕ) : ℝ) := by
    rw [prod_const, card_range, zero_pow hj, Nat.cast_zero]

/-- **The perturbed weights.** `κ = (1 + ε)²`. -/
theorem exists_weight (n d m : ℕ) : ∃ (v : ℕ → ℝ) (κ : ℝ), 1 < κ ∧ (∀ a, 0 < v a) ∧
    (∀ a c, a + c + 1 + (n - m) ≤ 2 * d → κ * (v a * v c) ≤ v (a + 1) * v (c + 1)) ∧
    ∀ D E : Family n, W n d m D < W n d m E → ∑ A ∈ D, v A.card < ∑ A ∈ E, v A.card := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ D E : Family n, W n d m D < W n d m E →
      ∑ A ∈ D, vv ε (n - m) d A.card < ∑ A ∈ E, vv ε (n - m) d A.card := by
    rw [eventually_all]; intro D
    rw [eventually_all]; intro E
    by_cases h : W n d m D < W n d m E
    · have l : ∀ F : Family n, Tendsto (fun ε => ∑ A ∈ F, vv ε (n - m) d A.card) (𝓝[>] 0) (𝓝 ((W n d m F : ℕ) : ℝ)) := fun F => by
        rw [W, Nat.cast_sum]
        exact tendsto_finsetSum _ fun A _ => (vv_lim n d m A.card).mono_left nhdsWithin_le_nhds
      filter_upwards [(l D).eventually_lt (l E) (by exact_mod_cast h)] with ε he _ using he
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have k1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have k2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  obtain ⟨ε, h1, h2, h3⟩ := (key.and (k1.and k2)).exists
  refine ⟨vv ε (n - m) d, (1 + ε) ^ 2, by nlinarith, vv_pos h2 _ _, fun a c h => ?_, h1⟩
  rw [vv_succ h2, vv_succ h2]
  have := mul_le_mul_of_nonneg_right (gg_mul h2 h3 h) (mul_pos (vv_pos h2 (n - m) d a) (vv_pos h2 (n - m) d c)).le
  linarith
end Ma
