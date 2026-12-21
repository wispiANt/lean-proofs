module

public import DebSokal.Foundation.Minors

/-!
# Passing a determinant inequality to zero

A controlled function differs from its value at zero by at most a constant times the
argument on the unit interval. Finite sums and products preserve this bound, so entrywise
control suffices to pass nonnegativity of a minor to the endpoint.
-/

@[expose] public section

noncomputable section
namespace Triangles
open Finset

def Controlled (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f x - f 0| ≤ C*x

namespace Controlled
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Controlled (fun _ => a) := by
  refine ⟨1,zero_lt_one, fun x hx _ => ?_⟩
  simpa using hx

theorem var : Controlled (fun x => x) := by
  refine ⟨1,zero_lt_one, fun x hx _ => ?_⟩
  simp [abs_of_nonneg hx]

theorem add (hf : Controlled f) (hg : Controlled g) : Controlled (fun x => f x + g x) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨a+b, add_pos ha hb, fun x hx h => ?_⟩
  rw [show f x + g x - (f 0 + g 0) = (f x - f 0) + (g x - g 0) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (fa x hx h) (gb x hx h))

theorem mul (hf : Controlled f) (hg : Controlled g) : Controlled (fun x => f x * g x) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨(a+|f 0|)*b + a*|g 0|,
    add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_pos_of_nonneg ha (abs_nonneg _)) hb)
      (mul_nonneg ha.le (abs_nonneg _)), fun x hx h => ?_⟩
  have bound : |f x| ≤ a + |f 0| := by
    calc
      _ = |(f x - f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left
        ((fa x hx h).trans (mul_le_of_le_one_right ha.le h)) _)
  rw [show f x * g x - f 0 * g 0 =
      f x * (g x - g 0) + (f x - f 0)*g 0 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (a+|f 0|)*(b*x) + (a*x)*|g 0| :=
      add_le_add (mul_le_mul bound (gb x hx h) (abs_nonneg _)
        (add_nonneg ha.le (abs_nonneg _))) (mul_le_mul_of_nonneg_right (fa x hx h) (abs_nonneg _))
    _ = _ := by ring

theorem nonneg (hf : Controlled f) (h : ∀ x, 0 < x → 0 ≤ f x) : 0 ≤ f 0 := by
  obtain ⟨a,ha,fa⟩ := hf
  by_contra! hneg
  obtain ⟨x,hx,hx'⟩ := exists_between
    (lt_min (show (0:ℝ) < 1 from zero_lt_one) (div_pos (neg_pos.mpr hneg) ha))
  have hu := (lt_div_iff₀ ha).mp (hx'.trans_le (min_le_right _ _))
  have hl : -f 0 ≤ a*x := calc
    _ ≤ f x - f 0 := by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (h x hx)
    _ ≤ _ := (le_abs_self _).trans (fa x hx.le (hx'.le.trans (min_le_left _ _)))
  rw [mul_comm] at hu
  exact (not_lt_of_ge hl) hu

variable {ι : Type*} {F : ι → ℝ → ℝ}

theorem sum (s : Finset ι) (h : ∀ i, Controlled (F i)) :
    Controlled (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod (s : Finset ι) (h : ∀ i, Controlled (F i)) :
    Controlled (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

end Controlled

theorem controlled_det (M : ℝ → Array2) (h : ∀ i j, Controlled (fun x => M x i j))
    {s : ℕ} (r c : Fin s → ℕ) : Controlled (fun x => det (M x) r c) := by
  simp only [det, Matrix.det_apply', Matrix.of_apply]
  exact Controlled.sum (F := fun σ : Equiv.Perm (Fin s) => fun x =>
    ((σ.sign : ℤ) : ℝ) * ∏ i, M x (r (σ i)) (c i)) univ
      (fun σ => (Controlled.const _).mul
        (Controlled.prod (F := fun i x => M x (r (σ i)) (c i)) univ (fun _ => h _ _)))

end Triangles
