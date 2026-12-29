module
public import Critical.Shift
public import Critical.Order
import Mathlib.Tactic.Linarith

@[expose] public section
open EF Finset
noncomputable section
namespace Critical
variable {r n t : ℕ} {q : ℝ}

theorem mass_sections (q : ℝ) (U : Family (n+1)) :
    μ q U = (1-q)*μ q (absent U) + q*μ q (present U) := by
  have dis : Disjoint ((absent U).image liftSet) ((present U).image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last n ∈ withLast B from mem_insert_self _ _))
  unfold μ
  conv_lhs => rw [split_family U]
  rw [sum_union dis, sum_image lift_inj.injOn, sum_image withLast_inj.injOn, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun X _ => ?_
    rw [liftSet,card_map,Nat.succ_sub (card_finset_fin_le X),pow_succ]
    ring
  · refine sum_congr rfl fun X _ => ?_
    rw [withLast,card_insert_of_notMem (last_out X),liftSet,card_map,
      Nat.succ_sub_succ_eq_sub,pow_succ]
    ring

theorem mass_univ (q : ℝ) (n : ℕ) : μ q (univ : Family n) = 1 := by
  induction n with
  | zero =>
    have e : (univ : Family 0) = {∅} := by ext X; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim _ _
    rw [μ,e,sum_singleton]; simp
  | succ n ih =>
    rw [mass_sections, show absent (univ : Family (n+1)) = univ by ext; simp,
      show present (univ : Family (n+1)) = univ by ext; simp, ih]
    ring

theorem mass_ball (hq : q ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : j ≤ n) :
    μ q (ball (univ : PointSet n) j) = F n q j := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [show ball (univ : PointSet 0) 0 = univ by ext X; simp only [mem_ball, inter_univ, mem_univ, iff_true]; exact card_finset_fin_le X, mass_univ, F_top]
  | succ n ih =>
    rcases hj.eq_or_lt with rfl | h
    · rw [show ball (univ : PointSet (n+1)) (n+1) = univ by
            ext X; simp [card_finset_fin_le X], mass_univ, F_top]
    have hj' : j ≤ n := by omega
    have he : absent (ball (univ : PointSet (n+1)) j) = ball univ j := by
      ext X; simp [liftSet]
    rw [mass_sections, he, ih hj', pascal hq ⟨Nat.cast_nonneg _, by exact_mod_cast hj'⟩]
    cases j with
    | zero =>
      rw [show present (ball (univ : PointSet (n+1)) 0) = ∅ by
            ext X; simp [withLast,card_insert_of_notMem (last_out X)]]
      simp [μ]
    | succ j =>
      rw [show present (ball (univ : PointSet (n+1)) (j+1)) = ball univ j by
            ext X; simp [withLast,liftSet],
          ih (by omega), Nat.cast_succ, add_sub_cancel_right]

theorem rank_ball (hq : q ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : j ≤ n) :
    rank n q (μ q (ball (univ : PointSet n) j)) = j := by
  rw [mass_ball hq hj]
  exact rank_F hq ⟨by linarith, by exact_mod_cast hj⟩

def Balls (t : ℕ) (U : Fin r → Family n) : Prop :=
  ∃ a : Fin r → ℕ, (∑ i, a i) = n-t ∧ ∀ i, U i = ball univ (a i)

/-- Converse equality direction of Theorem 3. -/
theorem balls_equality {U : Fin r → Family n} (h : Balls t U) {q : Fin r → ℝ}
    (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) :
    UnionBound (n-t) U ∧ (∑ i, rank n (q i) (μ (q i) (U i))) = ((n-t : ℕ) : ℝ) := by
  obtain ⟨a,ha,hU⟩ := h
  constructor
  · rw [funext hU]
    exact balls_union univ a (by simp [ha])
  have le (i) : a i ≤ n := by
    have e := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  simp_rw [hU, fun i => rank_ball (hq i) (le i)]
  rw [← Nat.cast_sum, ha]

end Critical
