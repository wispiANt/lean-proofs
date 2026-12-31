module
public import AsymmetricCovering.UnmarkedIndex
set_option synthInstance.maxSize 4096
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [DecidableEq K] [Fintype K]
variable (F : Frame I A K)
  (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
  (l : Bool → ℝ) (hl : ∑ u, l u = 1)

def law (s : Draw I K) :=
  mass (fun _ : I => mass (fun _ : Space I K => l)) s.1 *
    mass (fun _ : I => mass p) s.2

omit [Field K] [DecidableEq K] in
theorem nonnegative (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u) (s : Draw I K) :
    0 ≤ law p l s :=
  mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hn' _)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hn _ _)

include hp hl in
omit [Field K] in
theorem normalized : ∑ s, law p l s = 1 := by
  have h1 := Tower.normalized (fun _ : I => mass p) (fun _ => Tower.normalized p hp)
  have h2 := Tower.normalized (fun _ : I => mass (fun _ : Space I K => l))
    (fun _ => Tower.normalized _ (fun _ => hl))
  rw [Fintype.sum_prod_type]
  simp only [law,← mul_sum,h1,mul_one,h2]

include hp hl in
theorem project_line (x : Pt I K) (a : A) (f : Sample I K → ℝ) :
    (∑ s, law p l s * f (lineSample F s x a)) =
      ∑ y, (mass p y.1 * mass (fun _ : K => l) y.2) * f y := by
  let V := fun u => x.2 + ray F a u
  let g := fun r : K → Bool => ∑ m, mass p m * f (m,r)
  let L := fun _ : Space I K => l
  have hL := Tower.normalized L (fun _ => hl)
  have hV : Function.Injective V := fun _ _ e => ray_inj F a (add_left_cancel e)
  have h := coordinate (fun _ : I => mass L) (fun _ => hL) x.1
    (fun b => g (fun u => b (V u)))
  rw [marginal L (fun _ => hl) V hV g] at h
  refine Eq.trans (Eq.trans ?_ h) ?_
  · rw [Fintype.sum_prod_type]
    simp only [law,lineSample,mul_assoc,← mul_sum]
    refine sum_congr rfl fun r _ => ?_
    congr 1
    exact coordinate (fun _ : I => mass p) (fun _ => Tower.normalized p hp) x.1
      (fun m => f (m,fun u => r x.1 (V u)))
  · rw [Fintype.sum_prod_type]
    simp only [g,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun r _ => by rw [← mul_assoc,mul_comm _ (mass p m)]

include hp hl in
omit [Field K] in
theorem project_mark (i : I) (f : (Space I K → Bool) → ℝ) :
    (∑ s, law p l s * f (s.2 i)) = ∑ y, mass p y * f y := by
  have h1 := coordinate (fun _ : I => mass p) (fun _ => Tower.normalized p hp) i f
  have h2 := Tower.normalized (fun _ : I => mass (fun _ : Space I K => l))
    (fun _ => Tower.normalized _ (fun _ => hl))
  rw [Fintype.sum_prod_type]
  simp only [law,mul_assoc,← mul_sum]
  rw [← sum_mul,h2,one_mul,h1]

end
end AsymmetricCovering.Geometry.First
