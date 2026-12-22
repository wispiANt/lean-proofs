module

public import EH26.ObserveCalibrate

/-! Exact midpoint quadrature from the *existing* finite sample law.
An arbitrary cut anchors the CDF, so even the endpoint 0 need not be
among the cuts. No assumptions about the spacing of sample atoms. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical

def sign (y z : Rat) := if z < y then (1:Rat) else if y < z then -1 else 0
def shift (a z : Rat) := 2*(a - bit (z < a))
def score (L : Law Rat) (a y : Rat) := L.mean fun z => sign y z + shift a z

theorem score_bound (L : Law Rat) {a : Rat} (p : 0 ≤ a) (q : a ≤ 1) (y : Rat) :
    -3 ≤ score L a y ∧ score L a y ≤ 3 := by
  have b (x : Rat) : -3 ≤ sign y x + shift a x ∧ sign y x + shift a x ≤ 3 := by
    have s : -1 ≤ sign y x ∧ sign y x ≤ 1 := by
      unfold sign; split; · grind
      split <;> grind
    have := bit_nn (x < a)
    have := bit_le (x < a)
    unfold shift
    grind
  constructor
  · rw [← L.constant (-3)]
    exact mono _ fun x _ => (b x).1
  · rw [← L.constant 3]
    exact mono _ fun x _ => (b x).2

def inside (l r y : Rat) := bit (l ≤ y ∧ y < r)
def offset (a l z : Rat) := a - bit (z < a) + bit (z < l)

theorem offset_mean (zs : List Rat) {a l : Rat} (ha : a ∈ zs) (hl : l ∈ zs)
    (p : 0 ≤ a) (q : a ≤ 1) (u : 0 ≤ l) (v : l ≤ 1) :
    (thresholds zs).choose.mean (offset a l) = l := by
  by_cases h : a ≤ l
  · have e : offset a l = fun z => a + bit (a ≤ z ∧ z < l) := by
      funext z; unfold offset bit; grind
    rw [e,Law.add,Law.constant,(thresholds zs).choose_spec.2 _ ha _ hl p h v]
    grind
  have e : offset a l = fun z => a + -1 * bit (l ≤ z ∧ z < a) := by
    funext z; unfold offset bit; grind
  rw [e,Law.add,Law.constant,Law.scale,
    (thresholds zs).choose_spec.2 _ hl _ ha u (by grind) q]
  grind

def weight (a l r z : Rat) := 2*offset a l z + inside l r z + -1

private theorem mirror (a l r y z : Rat) (h : l ≤ r) :
    inside l r y * (sign y z + shift a z) + inside l r z * (sign z y + shift a y) =
      inside l r y * weight a l r z + inside l r z * weight a l r y := by
  have f (x : Rat) : weight a l r x = shift a x + 2*bit (x < l) + inside l r x - 1 := by
    unfold weight shift offset; grind
  rw [f,f]
  generalize shift a y = s
  generalize shift a z = t
  unfold inside sign bit
  grind

theorem moment (zs : List Rat) {a l r : Rat} (ha : a ∈ zs) (hl : l ∈ zs) (hr : r ∈ zs)
    (p : 0 ≤ a) (q : a ≤ 1) (u : 0 ≤ l) (h : l ≤ r) (v : r ≤ 1) :
    let L := (thresholds zs).choose
    L.mean (fun y => inside l r y * score L a y) = (r-l)*(l+r-1) := by
  intro L
  let f := fun y z => inside l r y * (sign y z + shift a z)
  let g := fun y z => inside l r y * weight a l r z
  have e : L.mean (fun y => L.mean (f y)) = L.mean (fun y => L.mean (g y)) := by
    have dbl (k : Rat → Rat → Rat) :
        L.mean (fun y => L.mean (fun z => k y z + k z y)) =
          2 * L.mean (fun y => L.mean (k y)) := by
      simp only [Law.add]
      rw [← exchange L L k]
      grind
    apply mul_cancel_p _ (show (0:Rat) < 2 by decide)
    rw [Rat.mul_comm,Rat.mul_comm _ 2,← dbl,← dbl]
    exact congr_mean _ fun _ _ => congr_mean _ fun _ _ => mirror _ _ _ _ _ h
  have w : L.mean (inside l r) = r-l := (thresholds zs).choose_spec.2 _ hl _ hr u h v
  have j : L.mean (weight a l r) = l+r-1 := by
    unfold weight
    rw [Law.add,Law.add,Law.scale,w,Law.constant]
    have o : L.mean (offset a l) = l := offset_mean zs ha hl p q u (by grind)
    rw [o]; grind
  simp only [f,g,Law.scale,j] at e
  unfold score
  rw [e]
  simp only [Law.mean,sum_total,← Rat.mul_assoc,total_right]
  rw [Law.mean,sum_total] at w
  rw [w]

end EH26.Noise
