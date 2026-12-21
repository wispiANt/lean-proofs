module

public import TreeSwitchZero.Telescope

@[expose] public section


/-! Wu and Yang, Proposition 2.2(iii) in the coordinate of ω.
For the paired case a basis selects some row labels and some coordinate
labels. The denominator argument works even without independence. -/
namespace TreeSwitchZero.Residue
noncomputable section
open Finset MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Col (I : Type) := I × Bool
abbrev Paired (I : Type) := Matrix I (Col I) ℝ
def row (A : Paired I) (i : I) : Pol (Col I) := form A X i
def rows (A : Paired I) := ∏ i, row A i
def coord (I : Type) [Fintype I] : Pol (Col I) := ∏ j, X j

theorem row_ne (A : Paired I) (i : I) (j : Col I) (h : A i j ≠ 0) :
    row A i ≠ 0 := by
  intro hz
  have e := congrArg (eval (fun k => if k = j then (1 : ℝ) else 0)) hz
  simp [row, form, MvPolynomial.algebraMap_eq] at e
  exact h e

def basisRatio (A : Paired I) (s : Finset I) (t : Finset (Col I)) : RatFun (Col I) :=
  inc (coord I) / inc ((∏ i ∈ s, row A i) * ∏ j ∈ t, X j)

/-- Real linear combinations of the labelled fractions. -/
inductive InSpan (A : Paired I) : RatFun (Col I) → Prop
  | basic (s t) : InSpan A (basisRatio A s t)
  | add {x y} : InSpan A x → InSpan A y → InSpan A (x + y)
  | scale (c : ℝ) {x} : InSpan A x → InSpan A (inc (C c) * x)

theorem clear_span (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0)
    {z : RatFun (Col I)} (h : InSpan A z) :
    ∃ H : Pol (Col I), inc (rows A) * z = inc H := by
  induction h with
  | basic s t =>
    have hn : (∏ i ∈ s, row A i) * (∏ j ∈ t, (X j : Pol (Col I))) ≠ 0 :=
      mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => row_ne A i _ (ha i false))
        (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
    refine ⟨(∏ i ∈ sᶜ, row A i) * ∏ j ∈ tᶜ, X j, ?_⟩
    rw [basisRatio, ← mul_div_assoc, div_eq_iff (inc_ne hn), ← map_mul, ← map_mul]
    unfold rows coord
    rw [← prod_mul_prod_compl s (row A), ← prod_mul_prod_compl t (fun j => (X j : Pol (Col I)))]
    apply congrArg inc
    ac_rfl
  | add _ _ hx hy =>
    obtain ⟨H,e⟩ := hx
    obtain ⟨K,f⟩ := hy
    exact ⟨H+K, by rw [mul_add, e, f, map_add]⟩
  | scale c _ hx =>
    obtain ⟨H,e⟩ := hx
    exact ⟨C c * H, by rw [mul_left_comm, e, map_mul]⟩

end
end TreeSwitchZero.Residue
