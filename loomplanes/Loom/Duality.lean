module
public import Loom.Defs
import Loom.Vendor.Farkas
public section
namespace Loom
open Finset Matrix
variable {V : Type} [DecidableEq V] [Fintype V]

theorem weak {H : Family V} {b : ℝ} (h : Match H b) : Lower H b := by
  obtain ⟨w,hw,cap,hb⟩ := h
  intro y hy cover
  calc
    b ≤ ∑ e ∈ H, w e := hb
    _ ≤ ∑ e ∈ H, w e * ∑ v ∈ e, y v :=
      sum_le_sum fun e he => le_mul_of_one_le_right (hw e he) (cover e he)
    _ = ∑ v, load H w v * y v := by
      simp only [load, sum_mul]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun e _ => ?_
      simp [mul_sum, ite_mul]
    _ ≤ ∑ v, y v := sum_le_sum fun v _ => mul_le_of_le_one_left (hy v) (cap v)

theorem duality (H : Family V) (_hne : ∀ e ∈ H, e.Nonempty) (b : ℝ) :
    Lower H b ↔ Match H b := by
  refine ⟨fun h => ?_, weak⟩
  let A : Matrix (Option V) (Finset V ⊕ Option V) ℝ := Matrix.of fun i j =>
    Sum.elim (fun e => if e ∈ H then Option.elim i (-1) (fun v => if v ∈ e then 1 else 0)
      else 0) (fun k => if i = k then 1 else 0) j
  let c : Option V → ℝ := fun i => Option.elim i (-b) (fun _ => 1)
  have feasible : ∃ x, 0 ≤ x ∧ A *ᵥ x = c := by
    apply (Matrix.exists_nonneg_mulVec_eq_iff A c).2
    intro y hy
    have yn (i : Option V) : 0 ≤ y i := by
      simpa [vecMul, dotProduct, A] using hy (Sum.inr i)
    simp only [dotProduct, Fintype.sum_option, c, Option.elim_none, Option.elim_some, mul_one]
    by_cases hz : y none = 0
    · simpa [hz] using sum_nonneg (s := univ) (fun v _ => yn (some v))
    have hp := lt_of_le_of_ne (yn none) (Ne.symm hz)
    have cv (e : Finset V) (he : e ∈ H) : 1 ≤ ∑ v ∈ e, y (some v) / y none := by
      rw [← sum_div, le_div_iff₀ hp, one_mul]
      have hh := hy (Sum.inl e)
      simp [vecMul, dotProduct, Fintype.sum_option, A, he, mul_ite] at hh
      linarith
    have cost := h (fun v => y (some v) / y none) (fun v => div_nonneg (yn _) hp.le) cv
    rw [← sum_div, le_div_iff₀ hp] at cost
    linarith
  obtain ⟨x,hx,heq⟩ := feasible
  refine ⟨fun e => x (.inl e), fun _ _ => hx _, fun v => ?_, ?_⟩
  · have hv := congrFun heq (some v)
    simp [mulVec, dotProduct, Fintype.sum_sum_type, A, c, ite_mul, ← sum_filter] at hv
    unfold load
    rw [← sum_filter]
    linarith [show 0 ≤ x (.inr (some v)) from hx _]
  · have hn := congrFun heq none
    simp [mulVec, dotProduct, Fintype.sum_sum_type, A, c, ite_mul] at hn
    linarith [show 0 ≤ x (.inr none) from hx _]
end Loom
