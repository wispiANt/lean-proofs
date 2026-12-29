module
public import Critical.SmallB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology
namespace Critical.TwoRow
variable {k l : ℕ} {U : Family (k+l)} {q α B : ℝ}

theorem fiber_anti (d : Downward U) {A C : PointSet k} (s : A ⊆ C) :
    fiber U C ⊆ fiber U A := by
  intro X h
  rw [mem_fiber] at h ⊢
  exact d _ h _ (union_subset_union (map_subset_map.mpr s) (Subset.refl _))

theorem fiber_bounds (hq : q ∈ Set.Ioo (0:ℝ) 1) (d : Downward U) :
    μ q (fiber U (univ : PointSet k)) ≤ μ q U ∧ μ q U ≤ μ q (fiber U (∅ : PointSet k)) := by
  have h : ∑ A : PointSet k, atomMass q A = 1 := mass_univ _ _
  rw [mass_split (k := k)]
  constructor
  · simpa only [← sum_mul,h,one_mul] using sum_le_sum (s := univ) (fun A _ =>
      mul_le_mul_of_nonneg_left (mass_mono hq (fiber_anti d (subset_univ A)))
        (show 0 ≤ atomMass q A from (wt_pos hq _ _).le))
  simpa only [← sum_mul,h,one_mul] using sum_le_sum (s := (univ : Family k)) (fun A _ =>
    mul_le_mul_of_nonneg_left (mass_mono hq (fiber_anti d (empty_subset A)))
      (show 0 ≤ atomMass q A from (wt_pos hq _ _).le))

theorem erase_left (A : PointSet k) (Y : PointSet l) (a : Fin k) :
    (glue A Y).erase (Fin.castAdd l a) = glue (A.erase a) Y := by
  ext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp [(sep a i).symm]

theorem unlock_step (hq : q ∈ Set.Ioo (0:ℝ) 1) (d : Downward U)
    (A : PointSet k) (a : Fin k) :
    atomMass q A*(μ q (fiber U (A.erase a))-μ q (fiber U A)) ≤
      μ q (unlock (Fin.castAdd l a) U)-μ q U := by
  have h (X : PointSet k) : fiber (unlock (Fin.castAdd l a) U) X = fiber U (X.erase a) := by
    ext Y; simp [erase_left]
  rw [mass_split (k := k),mass_split (k := k) q U,← sum_sub_distrib]
  simp only [h,← mul_sub]
  exact single_le_sum (f := fun X : PointSet k => atomMass q X*(μ q (fiber U (X.erase a))-μ q (fiber U X))) (fun X _ => mul_nonneg (wt_pos hq _ _).le
    (sub_nonneg.mpr (mass_mono hq (fiber_anti d (erase_subset _ _))))) (mem_univ A)

theorem atom_min (ha : 0 < α) (v : α ≤ q) (w : α ≤ 1-q) (A : PointSet k) :
    α^k ≤ atomMass q A := by
  conv_lhs => rw [← Nat.add_sub_of_le (card_finset_fin_le A),pow_add]
  exact mul_le_mul (pow_le_pow_left₀ ha.le v _) (pow_le_pow_left₀ ha.le w _)
    (pow_nonneg ha.le _) (pow_nonneg (ha.le.trans v) _)

theorem oscillation {f : PointSet k → ℝ} (h : ∀ A a, f (A.erase a)-f A ≤ B)
    (A : PointSet k) : f ∅-f A ≤ A.card*B := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have e := h (insert i A) i
    rw [erase_insert hi] at e
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith

theorem force_cost (hq : q ∈ Set.Ioo (0:ℝ) 1) (d : Downward U)
    (ha : 0 < α) (v : α ≤ q) (w : α ≤ 1-q)
    (h : ∀ a : Fin k, μ q (unlock (Fin.castAdd l a) U)-μ q U ≤ B) :
    μ q U-μ q (fiber U (univ : PointSet k)) ≤ (k:ℝ)/α^k*B := by
  have m (A : PointSet k) (a : Fin k) : μ q (fiber U (A.erase a))-μ q (fiber U A) ≤ B/α^k := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (atom_min ha v w A)
      (sub_nonneg.mpr (mass_mono hq (fiber_anti d (erase_subset _ _))))).trans
      ((unlock_step hq d A a).trans (h a))
  have z := oscillation (f := fun A => μ q (fiber U A)) m univ
  rw [card_univ,Fintype.card_fin,← mul_div_assoc,← div_mul_eq_mul_div] at z
  linarith only [z,(fiber_bounds hq d).2]
end Critical.TwoRow
