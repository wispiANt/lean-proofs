module

public import TreeSwitchZero.ParamMove
public import TreeSwitchZero.ExchangeGoal
public import TreeSwitchZero.FirstExchange

@[expose] public section


/-! Wu and Yang §4 for paired matrices. Iterate the shifted exchanges,
starting with a denominator-free replacement, then remove all factors
singular at zero by comparing orders. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

open Substitution
variable [Fintype J] [Fintype ι] [DecidableEq ι] [DecidableEq V]
  {e : J → V} {a : ι → Pol V} {q : Pol V} {M : Submodule ℝ (RatFun V)}

theorem ExchangeStep.iterate (step : ExchangeStep e a q M)
    (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0) (order pre post : List (ι × ι))
    (g : RatFun V) (hg : g ≠ 0) (ht : Tracks a q pre g)
    (hpre : pre ≠ []) (hs : order = pre ++ post)
    (hm : Moves e (twist a q) order M g 1) :
    Moves e (twist a q) order M (g * (post.map (factor a)).prod) 1 := by
  induction post generalizing pre g with
  | nil => simpa using hm
  | cons p post ih =>
    have hp : factor a p ≠ 0 := div_ne_zero (inc_ne (ha _)) (inc_ne (ha _))
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    apply ih (pre ++ [p]) _ (mul_ne_zero hg hp) (ht.next hg ha p) (by simp)
    · simpa using hs
    · exact hm.trans (step.move ha hq hg ht p hpre hs)

theorem ExchangeStep.ordered (step : ExchangeStep e a q M)
    (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0)
    (order : List (ι × ι)) (ho : order ≠ [])
    (hfirst : ∀ p ∈ order, (factor a p)⁻¹ ∈ M) :
    Moves e (twist a q) order M (order.map (factor a)).prod 1 := by
  cases order with
  | nil => contradiction
  | cons p post =>
    have hp : factor a p ≠ 0 := div_ne_zero (inc_ne (ha _)) (inc_ne (ha _))
    have ht : Tracks a q [p] (factor a p) := by
      simpa [factor] using (tracks_one a q).next one_ne_zero ha p
    rw [List.map_cons,List.prod_cons]
    apply step.iterate ha hq _ [p] post _ hp ht (by simp) rfl
    refine ⟨[], _, supported_C (hfirst p (by simp)),?_,by simp⟩
    rw [← map_mul,mul_inv_cancel₀ hp]
    simpa using (exact_zero (e := e) (w := twist a q))

variable {I : Type} [Fintype I] [DecidableEq I]

def pairedLabel (j : Col I) : Label I × Label I := (.inr j.1, .inl j)

theorem exchange_result (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0)
    (r : Col I) (b : Pol (Col I))
    (hb : Generic (Lin (Col I) ℝ) univ (arrangement A) b)
    (M : Submodule ℝ (RatFun (Col I))) (hM : ∀ z ∈ M, InSpan A z)
    (hfirst : ∀ j, (ratio A j)⁻¹ ∈ M) (d : RatFun (Col I)) (hd : d ≠ 0)
    (hn : ∀ z ∈ M, ∃ H ∈ numerators univ (arrangement A), inc H = d * z)
    (step : ExchangeStep (Subtype.val : Directions r → Col I) (arrangement A) b M) :
    ∃ (q Δ : MvPolynomial (Label I) ℝ)
      (θ : MvPolynomial (Label I) (RatFun (Col I)))
      (x : Poly (Label I) (Vec (Directions r) (Col I))),
      q ≠ 0 ∧ constantCoeff Δ ≠ 0 ∧ InSpan A (constantCoeff θ) ∧
      rep ((upper (Subtype.val : Directions r → Col I) univ (twist (arrangement A) b)).D x) =
        extend q * (extend Δ - C (∏ j, ratio A j) * θ) := by
  let pairs := (univ : Finset (Col I)).toList.map pairedLabel
  have hb0 : b ≠ 0 := by
    intro hz
    have h := hb.2 ∅ (empty_subset _) (by rw [hz]; exact zero_mem _)
    exact arrangement_ne A ha (.inl r) (by simpa using h (arrangement_lin A (.inl r)))
  have hall (order) (perm : List.Perm order pairs) :
      ∃ (ps : List (MvPolynomial (Label I) ℝ))
          (z : MvPolynomial (Label I) (RatFun (Col I))),
        ps.prod ≠ 0 ∧ Supported M z ∧
        ExactTop (Subtype.val : Directions r → Col I) (twist (arrangement A) b)
          (extend ps.prod - C (∏ j, ratio A j) * z) ∧
        ∀ p ∈ ps, Exchange.Possible order p := by
    have ho : order ≠ [] := by
      have h : pairedLabel r ∈ order := perm.mem_iff.mpr (by simp [pairs])
      exact List.ne_nil_of_mem h
    have hfirst' (p) (hp : p ∈ order) : (factor (arrangement A) p)⁻¹ ∈ M := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hp)
      exact hfirst j
    have heq : (order.map (factor (arrangement A))).prod = ∏ j, ratio A j := by
      rw [(perm.map _).prod_eq]
      unfold pairs
      rw [List.map_map, prod_map_toList]
      rfl
    have h := step.ordered (arrangement_ne A ha) hb0 order ho hfirst'
    rw [heq] at h
    obtain ⟨ps,z,hz,he,hp⟩ := h
    exact ⟨ps,z,List.prod_ne_zero (fun h => possible_ne (hp _ h) rfl),hz,
      by simpa only [mul_one] using he,hp⟩
  have hg : ∏ j, ratio A j ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => ratio_ne A ha j)
  obtain ⟨q,Δ,θ,hq,hΔ,hθ,x,hx⟩ := regular_exchange (arrangement_lin A) hb
    (pairedChart A ha r hb) d hd hn hg pairs hall
  exact ⟨q,Δ,θ,x,hq,hΔ,hM _ hθ,hx⟩

end
end TreeSwitchZero.Residue.Forms
