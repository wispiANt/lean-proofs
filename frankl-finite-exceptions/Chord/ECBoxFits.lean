module

public import Chord.ECBoxTable
public import Chord.MeanBoxParam
public import Chord.UpperECOriginModel

@[expose] public section

/-! The integer tests describe E and C at the two ends of the δ range. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n

namespace Bound

noncomputable def A₀ (w : Bound) (pos : Bool) (m : ℝ) : ℝ :=
  match w with
  | .lower => lowerEOriginA₀ pos m
  | .upper => originUpperEA₀ pos m
  | .curv => originCA₀ pos m
noncomputable def A₁ (w : Bound) (pos : Bool) (m : ℝ) : ℝ :=
  match w with
  | .lower => lowerEOriginA₁ pos m
  | .upper => originUpperEA₁ pos m
  | .curv => originCA₁ pos m
def γ (w : Bound) (pos : Bool) : ℝ :=
  match w with
  | .lower => if pos then 1 else -1
  | .upper => if pos then -1 else 1
  | .curv => 0
def τ (w : Bound) : ℝ :=
  match w with
  | .curv => 2
  | _ => 0
noncomputable def const (w : Bound) (m δ : ℝ) : ℝ :=
  match w with
  | .lower => -lowerEBound m δ
  | .upper => upperEBound m δ
  | .curv => -(8/5-(6/25)*m)
noncomputable def rate (w : Bound) (pos : Bool) (m δ : ℝ) : ℝ :=
  match w with
  | .curv => if pos then lowerEBound m δ else -upperEBound m δ
  | _ => 0

end Bound

/-- The ends of the δ range. -/
noncomputable def edge (last : Bool) (m : ℝ) : ℝ := if last then 28/25 else (2-m)/3

/-- The cap written as y(1-y) with y = (n₀+n₁μ)/2^20 ≤ 1/2. -/
structure CapFits (n₀ n₁ m₁ : ℕ) (m p : ℝ) : Prop where
  small : n₀+(n₁*m₁+16383)/16384 ≤ 524288
  cap : 1048576*(1048576*p) ≤ (n₀+n₁*m)*(1048576-(n₀+n₁*m))
  nonneg : 0 ≤ p

theorem CapFits.round {n₀ n₁ m₁ : ℕ} {m p : ℝ} (h : CapFits n₀ n₁ m₁ m p) (hm : m ≤ (m₁ : ℝ)/16384) :
    1048576*(1048576*p) ≤ (n₀+(n₁*m₁+16383)/16384 : ℕ)*(1048576-(n₀+(n₁*m₁+16383)/16384 : ℕ)) := by
  refine h.cap.trans ?_
  have h₁ : ((n₀+(n₁*m₁+16383)/16384 : ℕ) : ℝ) ≤ 524288 := by exact_mod_cast h.small
  have h₂ : n₁*m₁ ≤ 16384*((n₁*m₁+16383)/16384) := by omega
  have h₃ : (n₁ : ℝ)*m₁ ≤ 16384*((n₁*m₁+16383)/16384 : ℕ) := by exact_mod_cast h₂
  have h₄ := mul_le_mul_of_nonneg_left hm (c n₁)
  have h₅ : (n₀ : ℝ)+n₁*m ≤ (n₀+(n₁*m₁+16383)/16384 : ℕ) := by rw [Nat.cast_add]; linarith
  nlinarith

macro "lin_form" : tactic => `(tactic| (rw [IsLin,abs_le]; constructor <;> push_cast <;> linarith))

theorem level_first {m x : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hx₁ : x ≤ 1/2) :
    1747626+(1492473 : ℝ)*x^2-2097153*x ≤ 1048576*lowerEOriginVariance m ((2-m)/3) := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 2-(1/3+109/100)*(x+m))
  unfold lowerEOriginVariance; linarith [mul_nonneg (hm.trans hx) (hm.trans hx),mul_self_le_mul_self (hm.trans hx) hx₁]

theorem level_last {m x : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hx₁ : x ≤ 1/2) :
    2222981+(1142947 : ℝ)*x^2-2222982*x ≤ 1048576*lowerEOriginVariance m (28/25) := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 212/100-(109/100)*(x+m))
  unfold lowerEOriginVariance; linarith [mul_nonneg (hm.trans hx) (hm.trans hx),mul_self_le_mul_self (hm.trans hx) hx₁]

set_option maxHeartbeats 1000000 in
theorem etab_fits (w : Bound) (pos last : Bool) {n₀ n₁ m₁ : ℕ} {m p : ℝ} (hm : 0 < m) (hm₁ : m ≤ (m₁ : ℝ)/16384)
    (hm₂ : m₁ ≤ 8192) (hp : CapFits n₀ n₁ m₁ m p) :
    EFits (etab n₀ n₁ w pos last) m₁ m (if pos then edge last m else 1-edge last m) (w.A₀ pos m) (w.A₁ pos m)
      (w.const m (edge last m)) (w.rate pos m (edge last m)) (lowerEOriginVariance m (edge last m)) p := by
  have hr : (m₁ : ℝ) ≤ 8192 := by exact_mod_cast hm₂
  have hx : (m₁ : ℝ)/16384 ≤ 1/2 := by linarith
  have hmh : m ≤ 1/2 := hm₁.trans hx
  have l₁ := level_first hm.le hm₁ hx
  have l₂ := level_last hm.le hm₁ hx
  have hV : 0 ≤ lowerEOriginVariance m (edge last m) := by
    unfold lowerEOriginVariance edge; split_ifs <;> nlinarith
  have hs := hp.small
  have hc := hp.round hm₁
  cases w <;> cases pos <;> cases last <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,hV,?_,hs.trans (by norm_num),hc,hp.nonneg⟩ <;>
    simp only [etab,edge,Bound.A₀,Bound.A₁,Bound.const,Bound.rate,lowerEOriginA₀,lowerEOriginA₁,originUpperEA₀,originUpperEA₁,
      originCA₀,originCA₁,lowerEBound,upperEBound,Bool.false_eq_true,ite_true,ite_false] <;>
    first
      | lin_form
      | (push_cast; exact l₁)
      | (push_cast; exact l₂)
      | linarith

end Chord.AnalyticKernel.MeanBox
