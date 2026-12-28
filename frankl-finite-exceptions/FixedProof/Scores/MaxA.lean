module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

/-! Finite martingales for Lemma 45: conditional expectations as averages over subgroups of a group that acts on a finite space, and
Doob's maximal inequality in `L²` from a pathwise inequality. -/
open Finset
open scoped BigOperators Classical

namespace Last.Sc
variable {𝔊 Ω : Type*} [Group 𝔊] [Fintype 𝔊] [MulAction 𝔊 Ω] [Fintype Ω] [Nonempty Ω]

/-- the conditional expectation given the information that is invariant under `H` -/
noncomputable def ce (H : Subgroup 𝔊) (f : Ω → ℝ) (ω : Ω) : ℝ := 𝔼 g : H, f ((g : 𝔊) • ω)

/-- `φ` is known at the level of `H` -/
def Meas (H : Subgroup 𝔊) (φ : Ω → ℝ) : Prop := ∀ h ∈ H, ∀ ω, φ (h • ω) = φ ω

/-- the mean over `Ω` -/
noncomputable def EE (f : Ω → ℝ) : ℝ := 𝔼 ω, f ω

variable {H K : Subgroup 𝔊} {f f' φ : Ω → ℝ}

theorem EE_smul (g : 𝔊) (f : Ω → ℝ) : EE (fun ω => f (g • ω)) = EE f :=
  Fintype.expect_equiv (MulAction.toPerm g) _ _ fun _ => rfl

theorem EE_ce : EE (ce H f) = EE f := by
  unfold EE ce
  rw [Finset.expect_comm]
  exact (Finset.expect_congr rfl fun (g : H) _ => EE_smul (g : 𝔊) f).trans (Fintype.expect_const _)

theorem EE_add (f f' : Ω → ℝ) : EE (fun ω => f ω + f' ω) = EE f + EE f' := expect_add_distrib _ _ _
theorem EE_sub (f f' : Ω → ℝ) : EE (fun ω => f ω - f' ω) = EE f - EE f' := expect_sub_distrib _ _ _
theorem EE_mul (c : ℝ) (f : Ω → ℝ) : EE (fun ω => c * f ω) = c * EE f := (mul_expect _ _ _).symm
theorem EE_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) : EE (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, EE (f i) := expect_sum_comm _ _ _
theorem EE_mono (h : ∀ ω, f ω ≤ f' ω) : EE f ≤ EE f' := expect_le_expect fun ω _ => h ω
theorem EE_nonneg (h : ∀ ω, 0 ≤ f ω) : 0 ≤ EE f := expect_nonneg fun ω _ => h ω
theorem EE_const (c : ℝ) : EE (fun _ : Ω => c) = c := Fintype.expect_const c

theorem ce_smul {h : 𝔊} (hh : h ∈ H) (ω : Ω) : ce H f (h • ω) = ce H f ω := by
  unfold ce
  refine Fintype.expect_equiv (Equiv.mulRight (⟨h, hh⟩ : H)) _ _ fun g => ?_
  simp [mul_smul]

theorem ce_meas : Meas H (ce H f) := fun _ hh ω => ce_smul hh ω

theorem ce_of_meas (h : Meas H φ) : ce H φ = φ := by
  ext ω; unfold ce
  rw [Finset.expect_congr rfl fun (g : H) _ => h g g.2 ω, Fintype.expect_const]

theorem ce_mul_meas (h : Meas H φ) (f : Ω → ℝ) : ce H (fun ω => φ ω * f ω) = fun ω => φ ω * ce H f ω := by
  ext ω; unfold ce
  rw [mul_expect]
  exact Finset.expect_congr rfl fun g _ => by dsimp only; rw [h g g.2 ω]

theorem EE_mul_ce (h : Meas H φ) (f : Ω → ℝ) : EE (fun ω => φ ω * f ω) = EE (fun ω => φ ω * ce H f ω) := by
  rw [← EE_ce (H := H), ce_mul_meas h]

theorem ce_add (f f' : Ω → ℝ) : ce H (fun ω => f ω + f' ω) = fun ω => ce H f ω + ce H f' ω := by
  ext ω; exact expect_add_distrib _ _ _

theorem ce_sub (f f' : Ω → ℝ) : ce H (fun ω => f ω - f' ω) = fun ω => ce H f ω - ce H f' ω := by
  ext ω; exact expect_sub_distrib _ _ _

theorem ce_mono (h : ∀ ω, f ω ≤ f' ω) (ω : Ω) : ce H f ω ≤ ce H f' ω := expect_le_expect fun g _ => h _

theorem abs_ce (ω : Ω) : |ce H f ω| ≤ ce H (fun ω => |f ω|) ω := abs_expect_le _ _

theorem sq_ce (ω : Ω) : ce H f ω ^ 2 ≤ ce H (fun ω => f ω ^ 2) ω := by
  unfold ce
  have := expect_mul_sq_le_sq_mul_sq (s := (univ : Finset H)) (fun _ => (1 : ℝ)) fun g => f ((g : 𝔊) • ω)
  simpa [Fintype.expect_const] using this

theorem Meas.anti (h : Meas H φ) (hKH : K ≤ H) : Meas K φ := fun g hg ω => h g (hKH hg) ω

/-- the tower property: more information first -/
theorem ce_ce (hKH : K ≤ H) (f : Ω → ℝ) : ce H (ce K f) = ce H f := by
  ext ω; unfold ce
  rw [Finset.expect_comm]
  rw [← Fintype.expect_const (𝔼 g : H, f ((g : 𝔊) • ω)) (ι := K)]
  refine Finset.expect_congr rfl fun k _ => ?_
  refine Fintype.expect_equiv (Equiv.mulLeft (⟨k, hKH k.2⟩ : H)) _ _ fun g => ?_
  simp [mul_smul]

theorem ce_of_le (hKH : K ≤ H) (f : Ω → ℝ) : ce K (ce H f) = ce H f := ce_of_meas (ce_meas.anti hKH)

/-! ### Doob's inequality -/

/-- the running maximum -/
noncomputable def rmax (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | k + 1 => max (rmax x k) (x (k + 1))

theorem rmax_succ (x : ℕ → ℝ) (k : ℕ) : rmax x (k + 1) = max (rmax x k) (x (k + 1)) := rfl
theorem rmax_zero (x : ℕ → ℝ) : rmax x 0 = x 0 := rfl

theorem le_rmax (x : ℕ → ℝ) {i k : ℕ} (h : i ≤ k) : x i ≤ rmax x k := by
  induction k, h using Nat.le_induction with
  | base => cases i <;> simp [rmax]
  | succ k _ ih => exact ih.trans (le_max_left _ _)

theorem rmax_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (k : ℕ) : 0 ≤ rmax x k := (hx 0).trans (le_rmax x (Nat.zero_le k))

theorem rmax_congr {x y : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, x i = y i) : rmax x k = rmax y k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => rw [rmax_succ, rmax_succ, ih fun i hi => h i (by omega), h (k + 1) le_rfl]

/-- the pathwise Doob inequality for nonnegative sequences -/
theorem doob_path (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    rmax x n ^ 2 ≤ 4 * x n ^ 2 - 4 * ∑ k ∈ range n, rmax x k * (x (k + 1) - x k) := by
  have key : ∀ n, rmax x n ^ 2 - 2 * rmax x n * x n + 2 * ∑ k ∈ range n, rmax x k * (x (k + 1) - x k) ≤ 0 := by
    intro n
    induction n with
    | zero => rw [rmax_zero]; simp; nlinarith [sq_nonneg (x 0)]
    | succ k ih =>
      rw [sum_range_succ, rmax_succ]
      rcases le_total (x (k + 1)) (rmax x k) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith [sq_nonneg (x (k + 1) - rmax x k)]
  have h1 := key n
  nlinarith [sq_nonneg (rmax x n - 2 * x n)]

/-- **Doob's maximal inequality** in `L²` for `ce (G i) g`, the information increasing with `i` -/
theorem doob {G : ℕ → Subgroup 𝔊} (hG : ∀ i, G (i + 1) ≤ G i) (g : Ω → ℝ) (n : ℕ) :
    EE (fun ω => rmax (fun i => |ce (G i) g ω|) n ^ 2) ≤ 4 * EE (fun ω => g ω ^ 2) := by
  have anti : ∀ i k, i ≤ k → G k ≤ G i := fun i k h => by
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hG k).trans ih
  set x : Ω → ℕ → ℝ := fun ω i => |ce (G i) g ω| with hx
  have x0 : ∀ ω k, 0 ≤ x ω k := fun _ _ => abs_nonneg _
  have mx : ∀ k, Meas (G k) (fun ω => rmax (x ω) k) := by
    intro k h hh ω
    exact rmax_congr fun i hi => by simp only [x]; rw [ce_smul (anti i k hi hh)]
  have step : ∀ k, 0 ≤ EE (fun ω => rmax (x ω) k * (x ω (k + 1) - x ω k)) := by
    intro k
    have e1 : EE (fun ω => rmax (x ω) k * x ω (k + 1)) = EE (fun ω => rmax (x ω) k * ce (G k) (fun ω => x ω (k + 1)) ω) := EE_mul_ce (mx k) _
    have e2 : ∀ ω, x ω k ≤ ce (G k) (fun ω => x ω (k + 1)) ω := fun ω => by
      have := abs_ce (H := G k) (f := ce (G (k + 1)) g) ω
      rwa [ce_ce (hG k)] at this
    have e3 : EE (fun ω => rmax (x ω) k * x ω k) ≤ EE (fun ω => rmax (x ω) k * x ω (k + 1)) := by
      rw [e1]; exact EE_mono fun ω => mul_le_mul_of_nonneg_left (e2 ω) (rmax_nonneg (x0 ω) k)
    have e4 : EE (fun ω => rmax (x ω) k * (x ω (k + 1) - x ω k)) = EE (fun ω => rmax (x ω) k * x ω (k + 1)) - EE (fun ω => rmax (x ω) k * x ω k) := by
      rw [← EE_sub]; congr 1; ext ω; ring
    linarith
  have p := EE_mono (fun ω => doob_path (x ω) (x0 ω) n)
  rw [EE_sub, EE_mul, EE_mul, EE_sum] at p
  have s0 : 0 ≤ ∑ k ∈ range n, EE (fun ω => rmax (x ω) k * (x ω (k + 1) - x ω k)) := sum_nonneg fun k _ => step k
  have j : EE (fun ω => x ω n ^ 2) ≤ EE (fun ω => g ω ^ 2) := by
    have := EE_mono (fun ω => (show x ω n ^ 2 ≤ ce (G n) (fun ω => g ω ^ 2) ω by simp only [x, sq_abs]; exact sq_ce ω))
    rwa [EE_ce] at this
  linarith

end Last.Sc
