module

public import Pilot.Halve
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset
variable {I X : Type} [Fintype I] [Fintype X] {d : ℕ}
variable (w : I → X → X → Fin d → ℝ)

noncomputable def score (G : I → Equiv.Perm X) (j : Fin d) : ℝ :=
  ∑ i, ∑ x, w i x (G i x) j

theorem step_score (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1)
    (a : ℕ) (F : Fin (2^(a+1)) → I → Equiv.Perm X) :
    ∃ G : Fin (2^a) → I → Equiv.Perm X,
      ∑ j, |(∑ t, score w (G t) j) - (∑ t, score w (F t) j) / 2| ≤ 2*(d : ℝ) := by
  let r : (Bool × Fin (2^a)) ≃ Fin (2^(a+1)) :=
    Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
  let H := fun b (u : Fin (2^a) × I) => F (r (b,u.1)) u.2
  let v := fun u : Fin (2^a) × I => w u.2
  obtain ⟨Q,hQ⟩ := halve H v (fun u => hw u.2)
  refine ⟨fun t i => Q (t,i), ?_⟩
  have eq (j) : (∑ t, score w (F t) j) =
      ∑ e : Edge (Fin (2^a) × I) X, v e.2.1 e.2.2 (dst H e) j := by
    rw [← Equiv.sum_comp r (fun t => score w (F t) j)]
    simp only [Edge,Fintype.sum_prod_type,score,H,v,dst]
  simp only [eq]
  unfold score
  simpa only [Fintype.sum_prod_type,v] using hQ

/-- Keep the error scaled by the denominator. The recurrence is
E(2K) ≤ 2 E(K) + 4d, including when there are no tracked coordinates. -/
theorem dyadic (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1)
    (a : ℕ) (F : Fin (2^a) → I → Equiv.Perm X) :
    ∃ G : I → Equiv.Perm X, ∑ j, |(2:ℝ)^a * score w G j - ∑ t, score w (F t) j| ≤
      ((2:ℝ)^a - 1) * (4*d) := by
  induction a with
  | zero =>
    let t : Fin (2^0) := ⟨0,by decide⟩
    refine ⟨F t,?_⟩
    simp [t]
  | succ a ih =>
    obtain ⟨H,hH⟩ := step_score w hw a F
    obtain ⟨G,hG⟩ := ih H
    refine ⟨G,?_⟩
    let A := fun j => (2:ℝ)^a * score w G j - ∑ t, score w (H t) j
    let B := fun j => (∑ t, score w (H t) j) - (∑ t, score w (F t) j) / 2
    have eq (j) : (2:ℝ)^(a+1) * score w G j - ∑ t, score w (F t) j =
        2 * (A j + B j) := by unfold A B; ring
    simp only [eq,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),← mul_sum]
    have h := sum_le_sum (s := univ) (fun j _ => abs_add_le (A j) (B j))
    rw [sum_add_distrib] at h
    have le := h.trans (add_le_add hG hH)
    rw [pow_succ]
    linarith
end BrualdiShen.Long.Halving
