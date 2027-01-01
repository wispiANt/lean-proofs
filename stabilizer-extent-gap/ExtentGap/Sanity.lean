module
public import ExtentGap.Primal

noncomputable section
@[expose] public section
open Classical
namespace ExtentGap
variable {α : Type} {op : α → α → α} {s : α → ℂ}

theorem coordinate_bound (hs : Stabilizer op s) (x : α) : ‖s x‖ ≤ 1 := by
  obtain ⟨k,e,l,q,_,_,_,he,hz⟩ := hs
  by_cases h : x ∈ Set.range e
  · obtain ⟨y,rfl⟩ := h
    rw [he]
    have h1 : 1 ≤ Real.sqrt ((2 : ℝ)^k) :=
      Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
    cases q y <;> cases l y <;>
      simpa [norm_mul, phase, sign, scale, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)] using inv_le_one_of_one_le₀ h1
  · simp [hz x h]

theorem unit_cost (hs : Stabilizer op s) : 1 ∈ costs op s := by
  exact ⟨1, fun _ => s, fun _ => 1, fun _ => hs, fun p => by simp, by simp⟩

def basisState (x y : α) : ℂ := if x = y then 1 else 0

theorem basis_stabilizer (hop : ∀ x, op (op x x) x = x) (x : α) :
    Stabilizer op (basisState x) := by
  refine ⟨0, fun _ => x, fun _ => false, fun _ => false,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => (hop x).symm⟩,
    fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · simp [basisState, scale, phase, sign]
  · intro p hp
    exact ite_eq_right (fun h => hp ⟨fun _ => false, h⟩)

theorem basis_extent (hop : ∀ x, op (op x x) x = x) (x : α) :
    extent op (basisState x) = 1 := by
  have h := unit_cost (basis_stabilizer hop x)
  have hl : 1 ≤ sInf (costs op (basisState x)) := by
    apply le_csInf ⟨_,h⟩
    rintro _ ⟨k,u,c,hu,he,rfl⟩
    calc
      (1 : ℝ) = ‖basisState x x‖ := by simp [basisState]
      _ = ‖∑ i, c i * u i x‖ := by rw [he]
      _ ≤ ∑ i, ‖c i * u i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (coordinate_bound (hu i) x)
  have he := hl.antisymm (csInf_le ⟨0, fun _ => cost_nonneg⟩ h)
  simp [extent, ← he]

end ExtentGap
