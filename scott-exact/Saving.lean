module

public import Weighted

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- Intersection probability for two independent trace laws. -/
def gamma {V : Type} [DecidableEq V] (T : Family V) (w z : Finset V → ℝ) : ℝ :=
  ∑ S ∈ T, ∑ U ∈ T, w S * z U * (if Disjoint S U then 0 else 1)

/-- Equal split in the weighted splitting theorem, allowing distinct laws. -/
def Saving (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w z : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) → (∀ S ∈ T, 0 ≤ z S) →
    (∑ S ∈ T, w S) = 1 → (∑ S ∈ T, z S) = 1 →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      2^r * traceLoad r T w x p ≤ 1 - gamma T w z / 256 ∧
      2^r * traceLoad r T z (blue x) (1-p) ≤ 1 - gamma T w z / 256

theorem saving_of_weighted {r : ℕ} (h : Weighted r) : Saving r := by
  intro V _ _ T w z ht hw hz tw tz
  have mass : ∑ S ∈ T, ∑ U ∈ T, w S * z U = 1 := by
    simp_rw [← mul_sum, tz, mul_one, tw]
  have bound : gamma T w z ≤ 1 := by
    refine le_trans ?_ mass.le
    exact sum_le_sum fun S hs => sum_le_sum fun U hu =>
      mul_le_of_le_one_right (mul_nonneg (hw S hs) (hz U hu)) (by split <;> norm_num)
  let d := 1 - gamma T w z / 256
  have hd : 0 < d := by unfold d; linarith
  let scale := fun (u : Finset V → ℝ) S => u S / d
  obtain ⟨x,p,hx,hp,ha,hb⟩ := h V T (scale w) (scale z) ht
    (fun S hs => div_nonneg (hw S hs) hd.le) (fun S hs => div_nonneg (hz S hs) hd.le) (by
      calc
        _ = ((∑ S ∈ T, ∑ U ∈ T, w S * z U) - gamma T w z / 128) / d^2 := by
          unfold gamma scale
          simp only [sum_div, ← sum_sub_distrib]
          refine sum_congr rfl fun S _ => sum_congr rfl fun U _ => ?_
          field_simp
        _ ≤ 1 := by
          rw [mass, div_le_iff₀ (by positivity)]
          unfold d
          nlinarith [sq_nonneg (gamma T w z)])
  have back (u : Finset V → ℝ) (y : V → ℝ) (q : ℝ)
      (b : 2^r * traceLoad r T (scale u) y q ≤ 1) : 2^r * traceLoad r T u y q ≤ d := by
    have e : traceLoad r T (scale u) y q = traceLoad r T u y q / d := by
      unfold traceLoad scale
      rw [sum_div]
      exact sum_congr rfl fun S _ => by ring
    rw [e, ← mul_div_assoc, div_le_iff₀ hd, one_mul] at b
    exact b
  exact ⟨x,p,hx,hp,back _ _ _ ha,back _ _ _ hb⟩

end TwoColours
