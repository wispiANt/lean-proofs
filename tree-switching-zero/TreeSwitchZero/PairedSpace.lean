module

public import TreeSwitchZero.FormsPaired
public import TreeSwitchZero.FirstExchange

@[expose] public section


/-! The labelled basis fractions for the paired arrangement.
Multiplication by the product of the rows takes their real span
into the complementary-product space of the critical substitution. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Substitution Submodule
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (A : Paired I)

def basisValue (B : Finset (Label I)) : RatFun (Col I) :=
  inc (coord I) / inc (∏ i ∈ B, arrangement A i)

def space : Submodule ℝ (RatFun (Col I)) :=
  span ℝ {z | ∃ B : Finset (Label I), B.card = Fintype.card (Col I) ∧
    Lin (Col I) ℝ ≤ span ℝ (arrangement A '' (B : Set (Label I))) ∧ z = basisValue A B}

omit [DecidableEq I] in
lemma basis_span (B : Finset (Label I)) : InSpan A (basisValue A B) := by
  rw [basisValue, prod_sum_eq_prod_toLeft_mul_prod_toRight, mul_comm]
  exact InSpan.basic B.toRight B.toLeft

omit [DecidableEq I] in
lemma space_span {z : RatFun (Col I)} (h : z ∈ space A) : InSpan A z := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨B,_,_,rfl⟩ := hz
    exact basis_span _ _
  | zero =>
    simpa using InSpan.scale 0 (basis_span A ∅)
  | add _ _ _ _ hx hy => exact InSpan.add hx hy
  | smul c _ _ hx =>
    rw [real_smul]
    exact InSpan.scale c hx

variable (ha : ∀ i b, A i (i,b) ≠ 0)
include ha

lemma rows_ne : inc (rows A) ≠ 0 :=
  inc_ne (prod_ne_zero_iff.mpr fun i _ => row_ne A i _ (ha i false))

lemma clear_basis (B : Finset (Label I)) :
    inc (∏ i ∈ univ \ B, arrangement A i) = inc (rows A) * basisValue A B := by
  have hn : (∏ i ∈ B, arrangement A i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => arrangement_ne A ha i
  rw [basisValue, ← mul_div_assoc, eq_div_iff (inc_ne hn), ← map_mul, ← map_mul,
    prod_sdiff (subset_univ B), Fintype.prod_sum_type, mul_comm]
  rfl

theorem space_numerator (z : RatFun (Col I)) (h : z ∈ space A) :
    ∃ H ∈ numerators univ (arrangement A), inc H = inc (rows A) * z := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨B,hc,hs,rfl⟩ := hz
    exact ⟨_, subset_span ⟨B,subset_univ _,hc.trans lin_finrank.symm,hs,rfl⟩, clear_basis A ha B⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨p,hp,e⟩ := hx
    obtain ⟨q,hq,f⟩ := hy
    exact ⟨p+q, add_mem hp hq, by rw [map_add,e,f,mul_add]⟩
  | smul c _ _ hx =>
    obtain ⟨p,hp,e⟩ := hx
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    rw [smul_eq_C_mul,map_mul,e,real_smul,mul_left_comm]
    rfl

end
end TreeSwitchZero.Residue.Forms
