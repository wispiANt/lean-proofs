module
public import TruncatedKatona.EntropyFlow
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset Real Filter Topology
noncomputable section
namespace CubeEntropy
variable {α : Type*} [DecidableEq α] [Fintype α]

def energy (R : Finset (Finset α)) (a : Finset α → ℝ) :=
  total a - 2 * ∑ x ∈ R, log (a x)

lemma mass_row (a : Finset α → ℝ) (x : Finset α) :
    mass a 0 x = ∑ y, if Disjoint x y then a x * a y else 0 := by
  rw [mass, flow_zero, back, rev, sub_zero, flow, mul_sum, ← sum_filter]
  have he : univ.filter (fun y => Disjoint x y) = xᶜ.powerset := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_compl_iff_disjoint_left]
  rw [he]
  simp

lemma mass_pos_zero {a : Finset α → ℝ} (ha : ∀ x, 0 < a x) (x : Finset α) :
    0 < mass a 0 x := by
  rw [mass, flow_zero, back, rev, sub_zero]
  exact mul_pos (ha _) (flow_pos ha zero_le_one _)

lemma lower_energy {R : Finset (Finset α)} (σ : Equiv.Perm ↥R)
    (hs : ∀ x : ↥R, Disjoint x.val (σ x).val)
    {a : Finset α → ℝ} (ha : ∀ x, 0 < a x) : 0 ≤ energy R a := by
  have h : ∑ x : ↥R, (log (a x) + log (a (σ x))) ≤ ∑ x : ↥R, mass a 0 x := by
    apply sum_le_sum
    intro x _
    rw [← log_mul (ha _).ne' (ha _).ne', mass_row]
    apply (log_le_sub_one_of_pos (mul_pos (ha _) (ha _))).trans
    apply (sub_le_self _ zero_le_one).trans
    apply le_trans _ (single_le_sum (f := fun y => if Disjoint x.val y then a x * a y else 0)
      (fun y _ => by split <;> first | exact mul_nonneg (ha _).le (ha _).le | exact le_rfl)
      (mem_univ (σ x).val))
    simp [hs x]
  rw [sum_add_distrib, Equiv.sum_comp σ (fun x => log (a x.val))] at h
  rw [energy, sub_nonneg, two_mul, ← sum_attach R (fun x => log (a x))]
  apply h.trans
  change ∑ x ∈ R.attach, mass a 0 x.val ≤ total a
  rw [sum_attach R (mass a 0)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (mass_pos_zero ha x).le

lemma rescale {a : Finset α → ℝ} (ha : ∀ x, 0 < a x) (b : Finset α → ℝ) :
    total (fun x => b x * a x) ≤ ∑ x, b x ^ 2 * mass a 0 x := by
  let f := fun x y => if Disjoint x y then b x ^ 2 * (a x * a y) else 0
  have e : ∑ x, b x ^ 2 * mass a 0 x = ∑ x, ∑ y, f x y := by
    simp [mass_row, mul_sum, f, mul_ite]
  rw [e]
  suffices 2 * total (fun x => b x * a x) ≤
      (∑ x, ∑ y, f x y) + ∑ x, ∑ y, f y x by
    rw [sum_comm (f := fun x y => f y x)] at this
    linarith
  unfold total
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [mass_row, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  dsimp [f]
  simp only [disjoint_comm (a := y) (b := x)]
  split
  · nlinarith [mul_nonneg (sq_nonneg (b x - b y)) (mul_pos (ha x) (ha y)).le]
  · simp

lemma coordinate (R : Finset (Finset α)) {a : Finset α → ℝ} (ha : ∀ x, 0 < a x)
    (x : Finset α) {t : ℝ} (ht : 0 < t) {d : ℝ}
    (hd : ∀ b : Finset α → ℝ, (∀ y, 0 < b y) → d ≤ energy R b) :
    (1 - t^2) * mass a 0 x + 2 * (if x ∈ R then log t else 0) ≤ energy R a - d := by
  let b := fun y => if x = y then t else 1
  have hb : ∀ y, 0 < b y := fun y => by unfold b; split <;> positivity
  have e := hd (fun y => b y * a y) fun y => mul_pos (hb y) (ha y)
  have el : ∑ y ∈ R, log (b y * a y) =
      (if x ∈ R then log t else 0) + ∑ y ∈ R, log (a y) := by
    simp_rw [log_mul (hb _).ne' (ha _).ne']
    rw [sum_add_distrib]
    simp [b, apply_ite log]
  have ez : ∑ y, b y ^ 2 * mass a 0 y =
      total a + (t^2 - 1) * mass a 0 x := by
    have hf (y) : b y ^ 2 * mass a 0 y =
        mass a 0 y + if x = y then (t^2 - 1) * mass a 0 y else 0 := by
      unfold b
      split <;> ring
    simp_rw [hf]
    simp [sum_add_distrib, total]
  unfold energy at *
  rw [el] at e
  linarith [rescale ha b]

theorem scaling {R : Finset (Finset α)} (σ : Equiv.Perm ↥R)
    (hs : ∀ x : ↥R, Disjoint x.val (σ x).val) :
    ∃ a : ℕ → Finset α → ℝ, (∀ i z, 0 < a i z) ∧
      ∀ z, Tendsto (fun i => mass (a i) 0 z) atTop (𝓝 (if z ∈ R then 1 else 0)) := by
  let S : Set ℝ := {v | ∃ a, (∀ x, 0 < a x) ∧ energy R a = v}
  have hn : S.Nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact lower_energy σ hs ha
  have hd : ∀ b, (∀ y, 0 < b y) → sInf S ≤ energy R b :=
    fun b h => csInf_le hb ⟨b,h,rfl⟩
  obtain ⟨u,_,hu,h⟩ := exists_seq_tendsto_sInf hn hb
  change ∀ i, ∃ a, (∀ x, 0 < a x) ∧ energy R a = u i at h
  choose a ha he using h
  refine ⟨a,ha,?_⟩
  intro z
  have lim : Tendsto (fun i => energy R (a i) - sInf S) atTop (𝓝 0) := by
    simp_rw [he]
    simpa using hu.sub_const (sInf S)
  let r := fun i => mass (a i) 0 z
  have hr (i) : 0 < r i := mass_pos_zero (ha i) z
  split
  next hz =>
    have b (i) : (√(r i) - 1)^2 ≤ energy R (a i) - sInf S := by
      have hp := sqrt_pos.mpr (hr i)
      have hc := coordinate R (ha i) z (inv_pos.mpr hp) hd
      rw [ite_eq_left hz, log_inv, sub_mul, one_mul, inv_pow, sq_sqrt (hr i).le,
        inv_mul_cancel₀ (hr i).ne'] at hc
      change r i - 1 + 2 * -log √(r i) ≤ _ at hc
      nlinarith [sq_sqrt (hr i).le, log_le_sub_one_of_pos hp]
    have hl : Tendsto (fun i => √(r i)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
        (squeeze_zero (fun i => sq_nonneg _) b lim).sqrt
    simpa [sq_sqrt (hr _).le, r] using hl.pow 2
  next hz =>
    refine squeeze_zero (fun i => (hr i).le) ?_ (show
      Tendsto (fun i => 2 * (energy R (a i) - sInf S)) atTop (𝓝 0) by
        simpa using lim.const_mul 2)
    intro i
    have hc := coordinate R (ha i) z (show (0:ℝ) < 1/2 by norm_num) hd
    rw [ite_eq_right hz] at hc
    linarith [(mass_pos_zero (ha i) z)]
end CubeEntropy
