module

public import Joined.Tree.CurvatureAdjacentBudget
public import Joined.Tree.CurvatureSecondWeight

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- The actual second weighted residual for a bounded compact
smooth aggregate test. Its coefficient retains the two ordinary
Fourier norms and the quadratic Fourier norm. -/
theorem curvature_second_actual_smooth :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = a.d) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P B : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P) (hB : 0 ≤ B)
      (h h' : ℝ → ℝ) (hLip : ∀ x, |h' x| ≤ B)
      (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ B*y^2)
      (hd : ContDiff ℝ 4 (fun x => (h x : ℂ))) (hs : HasCompactSupport (fun x => (h x : ℂ)))
      (hd' : ContDiff ℝ 2 (fun x => (h' x : ℂ))) (hs' : HasCompactSupport (fun x => (h' x : ℂ))),
    let K := ((min b.K b.g : ℕ) : ℝ)
    let E : ℝ → ℂ := fun x => h x
    let E' : ℝ → ℂ := fun x => h' x
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    |centralPairMean f (fun o u t =>
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o)*h (v o.1+v o.2))| ≤
        (136*B+3200*(∫ x, ‖𝓕 E x‖)+160*(∫ x, ‖𝓕 E' x‖)+
          C*(∫ x, (1+x^2)*‖𝓕 E x‖))*(M : ℝ)^2/K := by
  obtain ⟨K₀,C,hC,H⟩ := curvature_second_weight_from_adjacent
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' hSize hLo hHi m c hc P B hP hMP hB
    h h' hLip hTaylor hd hs hd' hs' K E E' v
  let D := 800*(∫ x, ‖𝓕 E x‖)+2*B+40*(∫ x, ‖𝓕 E' x‖)+4*B
  have H' := H f hf hm hKM hgM hKi hgi hK₀' hSize hLo hHi m c hc P B hP hMP hB
    h h' hLip hTaylor hd hs D (fun i hi j hj =>
      curvature_actual_adjacent_budget f hf hm hKM hgM hKi hgi m c hc P hP hMP i j
        (abs_le.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩)
        (abs_le.mpr ⟨(mem_Ioc.mp hj).1.le,(mem_Ioc.mp hj).2⟩)
        h h' B B hB hB hLip hTaylor (hd.of_le (by norm_num)) hs hd' hs')
  exact H'.trans_eq (by dsimp only [D,E,E']; ring)

end WindowTree
