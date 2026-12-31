module
public import AsymmetricCovering.BoardReindex
public import AsymmetricCovering.BoardProject
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Global product law. Marks and reservations are sampled once for all short vectors. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K)
  (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
  (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
  (l : Bool → ℝ) (hl : ∑ u, l u = 1)

def world (s : Draw F I K U) :=
  mass (fun _ : I => mass (fun _ : Space I K => l)) s.1 *
    (mass (fun _ : I => mass p) s.2.1 * mass t s.2.2)

omit [Field I] [Field K] [Fintype Fˣ] [Fintype U] in
theorem world_nonneg (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u)
    (hn'' : ∀ u, 0 ≤ l u) (s : Draw F I K U) : 0 ≤ world p t l s :=
  mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hn'' _)
    (mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hn _ _)
      (prod_nonneg fun _ _ => hn' _ _))

theorem normalized {B V : Type} [Fintype B] [DecidableEq B] [Fintype V]
    (P : B → V → ℝ) (h : ∀ b, ∑ v, P b v = 1) : ∑ x, mass P x = 1 :=
  (Cells.total P).trans (by simp only [h,prod_const_one])

include hp ht hl in
omit [Field I] [Field K] in
theorem world_sum : ∑ s, world p t l s = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,world,← mul_sum]
  have h1 := normalized (fun _ : I => mass p) (fun _ => normalized p hp)
  have h2 := normalized (fun _ : I => mass (fun _ : Space I K => l))
    (fun _ => normalized _ (fun _ => hl))
  simp only [normalized t ht,mul_one,h1,h2]

include hp hl in
theorem project_line (x : Point I K U) (κ : Iˣ) (a : Dir F I)
    (f : LineSample F I K U → ℝ) :
    (∑ s, world p t l s * f (T.lineSample s x κ a)) =
      ∑ y, linePMF p t (fun _ => l) y * f y := by
  let V := fun u => x.2 + ray T.frame a u
  let g := fun r : K → Bool => ∑ m, mass p m * ∑ B, mass t B * f (r,m,B)
  let L := fun _ : Space I K => l
  have hL := normalized L (fun _ => hl)
  have hV : Function.Injective V := fun _ _ e => ray_inj T.frame a (add_left_cancel e)
  have h := coordinate (fun _ : I => mass L) (fun _ => hL) x.1.1
    (fun b => g (fun u => b (V u)))
  rw [marginal L (fun _ => hl) V hV g] at h
  simp only [Fintype.sum_prod_type,world,linePMF,weights,lineSample,sample,mul_assoc,← mul_sum]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun r _ => ?_
  congr 1
  exact coordinate (fun _ : I => mass p) (fun _ => normalized p hp) (x.1.1 + κ.val)
    (fun m => ∑ B, mass t B * f ((fun u => r x.1.1 (V u)),m,B))

include hp hl in
include T in
theorem project_shift (x : Point I K U) (κ : Iˣ)
    (f : (Space I K → Bool) × Exclusions F I K U → ℝ) :
    (∑ s, world p t l s * f (sample s x κ)) =
      ∑ y, weights p t y * f y := by
  have h := T.project_line p hp t l hl x κ (0,1) (fun y => f y.2)
  refine h.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [linePMF,mul_assoc,← mul_sum]
  rw [← sum_mul, normalized (fun _ : K => l) (fun _ => hl),one_mul]

end
end AsymmetricCovering.Geometry.Tower
