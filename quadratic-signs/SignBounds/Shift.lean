module
public import SignBounds.SharpBound
public import SignBounds.ParityBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

theorem shifted_energy (B : Mat n) (c : ℝ) :
    let f := fun x => max (centered B x - c) 0
    ∑ i, mass (diff i f) ≤ 2 * (mass f + c*∑ x, f x) := by
  intro f
  have edge (a b : ℝ) :
      ((max (a-c) 0 - max (b-c) 0)/2)^2 ≤
      ((max (a-c) 0 - max (b-c) 0)/2)*((a-b)/2) := by
    rcases le_total (a-c) 0 with ha|ha <;> rcases le_total (b-c) 0 with hb|hb <;>
      simp [ha,hb] <;> nlinarith
  calc
    _ ≤ ∑ i, ∑ x, diff i f x * diff i (centered B) x :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => edge _ _
    _ = _ := by
      simp_rw [pair_diff]
      unfold mass
      rw [sum_comm, mul_sum univ f c, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, ← lap, eigen]
      unfold f
      rcases le_total (centered B x-c) 0 with h|h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring

theorem diff_supported (f : Cube n → ℝ) (A : Finset (Cube n))
    (hz : ∀ x, x ∉ A → f x = 0) (i : Fin n) (x : Cube n)
    (hx : x ∉ edges A i) : diff i f x = 0 := by
  simp only [mem_edges, not_or] at hx
  simp [diff,hz x hx.1,hz _ hx.2]

theorem centered_anti (B : Mat n) (x : Cube n) : centered B (anti x) = centered B x := by
  have h (i) : sign (anti x i) = -sign (x i) := by
    unfold anti; cases x i <;> simp [sign]
  simp [centered,form,h]

theorem shifted (n : ℕ) : Parity.Shifted n := by
  intro B c _ f hs
  let A := univ.filter (fun x => 0 ≤ centered B x-c)
  let N := (Fintype.card (Cube n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hcard : 8*A.card ≤ Fintype.card (Cube n) := by
    unfold Parity.avg Parity.hit at hs
    rw [sum_boole,div_le_div_iff₀ hN (by norm_num),one_mul,mul_comm] at hs
    unfold A
    unfold N at hs
    exact_mod_cast hs
  have hz (x) (hx : x ∉ A) : f x = 0 := by
    simp [A] at hx
    exact max_eq_right (sub_nonpos.mpr hx.le)
  have hproj (i : Fin n) : mass (lowPart (diff i f)) ≤ 3/4 * mass (diff i f) := by
    obtain ⟨a,_,ha⟩ := low_linear f i
    have h : 4*(edges A i).card ≤ Fintype.card (Cube n) := by
      have := edges_card A i
      omega
    exact (project_bound (Certificate.linear_box n) f i _ h (diff_supported f A hz i) a ha).1
  have hp := sum_le_sum (s := univ) fun i _ => hproj i
  rw [← mul_sum] at hp
  have he : ∑ i, mass (diff i f) ≤ 2 * (mass f + c*∑ x, f x) := shifted_energy B c
  have hl := raw_gap f (fun x => by simp [f,centered_anti])
  change mass f / N ≤ 8*((∑ x, f x)/N)^2 + 7*c*((∑ x, f x)/N)
  field_simp
  change 4*(mass f * N - _) ≤ _ * N at hl
  linarith only [hl,mul_le_mul_of_nonneg_right he hN.le,mul_le_mul_of_nonneg_right hp hN.le]
end QuadraticSigns
