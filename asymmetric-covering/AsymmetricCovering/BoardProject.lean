module
public import AsymmetricCovering.Cells
@[expose] public section
namespace AsymmetricCovering.Cells
open Finset
open scoped Classical
noncomputable section
variable {A B U : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype U]

theorem marginal (p : B → U → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (i : A → B) (hi : Function.Injective i) (f : (A → U) → ℝ) :
    (∑ x, mass p x * f (fun a => x (i a))) =
      ∑ y, mass (fun a => p (i a)) y * f y := by
  let cut := fun (y : A → U) b u => if ∀ a, i a = b → y a = u then p b u else 0
  have he (x : B → U) (y : A → U) :
      mass (cut y) x = if y = (fun a => x (i a)) then mass p x else 0 := by
    split
    · rename_i h
      subst y
      refine prod_congr rfl fun b _ => ?_
      exact ite_eq_left (by intro a ha; exact congrArg x ha)
    · rename_i h
      obtain ⟨a,ha⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ (i a)) (show cut y (i a) (x (i a)) = 0 from
        ite_eq_right (fun hu => ha (hu a rfl)))
  have hg (y : A → U) : (∑ x, mass (cut y) x) = mass (fun a => p (i a)) y := by
    rw [total,← prod_subset (subset_univ (univ.image i)),prod_image hi.injOn]
    · exact prod_congr rfl fun a _ => by simp [cut,hi.eq_iff]
    · intro b _ hb
      have h (a) : i a ≠ b := fun e => hb (mem_image.mpr ⟨a,mem_univ a,e⟩)
      simp [cut,h,hp]
  simp_rw [← hg,sum_mul,he]
  rw [sum_comm (f := fun y x => (if y = (fun a => x (i a)) then mass p x else 0) * f y)]
  simp

omit [Fintype A] [DecidableEq A] in
theorem coordinate (p : B → U → ℝ) (hp : ∀ b, ∑ u, p b u = 1) (b : B) (f : U → ℝ) :
    ∑ x, mass p x * f (x b) = ∑ u, p b u * f u := by
  let q := fun a u => if a = b then p a u * f u else p a u
  have he (x : B → U) : mass q x = mass p x * f (x b) := by
    simp only [mass,q]
    rw [← prod_erase_mul _ _ (mem_univ b),← prod_erase_mul _
      (fun a => p a (x a)) (mem_univ b)]
    rw [ite_eq_left rfl,← mul_assoc]
    congr 2
    exact prod_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1
  simp_rw [← he]
  rw [total,prod_eq_single b]
  · simp [q]
  · intro a _ h
    simp [q,h,hp]
  · simp

end
end AsymmetricCovering.Cells
