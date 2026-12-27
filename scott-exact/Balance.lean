module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 2. A conditional expectation argument suffices for the asymptotic error. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]
abbrev Family (V : Type) := Finset (Finset V)

def load (H : Family V) (x : V → ℝ) := ∑ e ∈ H, ∏ i ∈ e, x i
def blue (x : V → ℝ) := fun i => 1 - x i
def valid (x : V → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1
def deg (H : Family V) (v : V) : ℝ := (H.filter (v ∈ ·)).card

omit [DecidableEq V] in
lemma flip_valid {x : V → ℝ} (hx : valid x) : valid (blue x) := by
  intro i
  exact ⟨sub_nonneg.mpr (hx i).2, sub_le_self _ (hx i).1⟩

lemma split_load (H : Family V) {x : V → ℝ} (hx : valid x) (v : V) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ deg H v ∧ ∀ t : ℝ,
      load H (Function.update x v t) = load H x + (t - x v) * d := by
  refine ⟨∑ e ∈ H.filter (v ∈ ·), ∏ i ∈ e.erase v, x i,
    sum_nonneg fun _ _ => prod_nonneg fun i _ => (hx i).1, ?_, ?_⟩
  · unfold deg
    exact (sum_le_sum (s := H.filter (v ∈ ·)) (g := fun _ => (1:ℝ))
      fun e _ => prod_le_one₀ (fun i _ => (hx i).1) (fun i _ => (hx i).2)).trans
        (by simp)
  · intro t
    unfold load
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : v ∈ e
    · rw [ite_eq_left h, ← mul_prod_erase _ _ h, ← mul_prod_erase e x h,
        Function.update_self]
      rw [prod_congr (s₁ := e.erase v) (f := Function.update x v t) rfl
        (fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _)]
      ring
    · rw [ite_eq_right h, mul_zero, add_zero]
      exact prod_congr rfl fun i hi =>
        Function.update_of_ne (show i ≠ v by rintro rfl; contradiction) _ _

def loss (H : Family V) (a b : ℝ) (x : V → ℝ) :=
  (load H x - a)^2 + (load H (blue x) - b)^2

lemma step (H : Family V) (a b : ℝ) {x : V → ℝ} (hx : valid x) (v : V) :
    ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
      loss H a b (Function.update x v t) ≤ loss H a b x + 2 * deg H v ^ 2 := by
  obtain ⟨d, hd, hd', h⟩ := split_load H hx v
  obtain ⟨c, hc, hc', k⟩ := split_load H (flip_valid hx) v
  have hf (t : ℝ) : blue (Function.update x v t) =
      Function.update (blue x) v (1-t) := by
    funext i
    by_cases hi : i = v <;> simp [blue, hi]
  have hs : d^2 + c^2 ≤ 2 * deg H v ^ 2 := by
    nlinarith [sq_le_sq₀ hd (hd.trans hd') |>.mpr hd',
      sq_le_sq₀ hc (hc.trans hc') |>.mpr hc']
  obtain ⟨hl,hu⟩ := hx v
  let L := 2 * ((load H x - a) * d - (load H (blue x) - b) * c)
  suffices ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ (t - x v) * L ≤ 0 ∧ (t - x v)^2 ≤ 1 by
    obtain ⟨t, ht, hL, ht'⟩ := this
    refine ⟨t, ht, ?_⟩
    unfold loss
    rw [hf, h, k, show blue x v = 1 - x v from rfl]
    unfold L at hL
    linarith only [hL, hs, mul_le_mul_of_nonneg_right ht'
      (show 0 ≤ d^2 + c^2 by positivity)]
  rcases le_total 0 L with hL | hL
  · exact ⟨0, Or.inl rfl, mul_nonpos_of_nonpos_of_nonneg (by linarith) hL, by nlinarith⟩
  · exact ⟨1, Or.inr rfl, mul_nonpos_of_nonneg_of_nonpos (by linarith) hL, by nlinarith⟩

lemma round (H : Family V) (a b : ℝ) (U : Finset V) (x : V → ℝ) (hx : valid x)
    (hi : ∀ i ∉ U, x i = 0 ∨ x i = 1) :
    ∃ y : V → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      loss H a b y ≤ loss H a b x + ∑ i ∈ U, 2 * deg H i ^ 2 := by
  induction U using Finset.induction_on generalizing x with
  | empty => exact ⟨x, fun i => hi i (by simp), by simp⟩
  | @insert v U hv ih =>
    obtain ⟨t, ht, h⟩ := step H a b hx v
    have hy : valid (Function.update x v t) := by
      intro i
      by_cases hi : i = v
      · rcases ht with rfl | rfl <;> simp [hi]
      · rw [Function.update_of_ne hi]
        exact hx i
    obtain ⟨y,hy',he⟩ := ih _ hy (by
      intro i hU
      by_cases hiv : i = v
      · simpa [hiv] using ht
      · rw [Function.update_of_ne hiv]
        exact hi i (by simp [hiv,hU]))
    refine ⟨y, hy', ?_⟩
    rw [sum_insert hv]
    linarith only [he,h]

theorem integral_load [Fintype V] (H : Family V) (A : Finset V) :
    load H (fun i => if i ∈ A then 1 else 0) =
      ((H.filter (· ⊆ A)).card : ℝ) := by
  unfold load
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ⊆ A
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi => ite_eq_left (h hi)
  · obtain ⟨i, hi, ha⟩ := not_subset.mp h
    rw [ite_eq_right (show ¬ e ⊆ A from fun hh => ha (hh hi))]
    exact prod_eq_zero hi (ite_eq_right ha)


lemma total_deg (H : Family V) {r : ℕ} (hr : ∀ e ∈ H, e.card = r) (U : Finset V) :
    ∑ i ∈ U, deg H i ≤ (r:ℝ) * H.card := by
  unfold deg
  simp_rw [← sum_boole]
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  rw [sum_boole, ← hr e he]
  exact Nat.cast_le.mpr (card_le_card fun i hi => (mem_filter.mp hi).2)

lemma load_restore (H : Family V) (D : Finset V) {x : V → ℝ} (hx : valid x) :
    load H x ≤ load (H.filter fun e => ¬ e ⊆ D) x + (2:ℝ)^D.card := by
  unfold load
  have h : H.filter (· ⊆ D) ⊆ D.powerset :=
    fun e he => mem_powerset.mpr (mem_filter.mp he).2
  rw [← sum_filter_add_sum_filter_not H (· ⊆ D), add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _e ∈ H.filter (· ⊆ D), (1:ℝ) :=
      sum_le_sum fun _ _ => prod_le_one₀ (fun i _ => (hx i).1) (fun i _ => (hx i).2)
    _ ≤ _ := by
      have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card h)
      simpa using hh

end TwoColours
