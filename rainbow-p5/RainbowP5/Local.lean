module

public import Std

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 2000000

-- r is 2 sqrt 2. All decimal cutoffs are cleared of denominators.
private theorem lower (r d t z : R) (hr : r^2 = 8) (hr' : 282 ≤ 100*r)
    (hd : 0 ≤ d) (hd' : d ≤ r) (hs : 0 ≤ t) (hs' : 1000*t ≤ 91)
    (hz : 0 ≤ z) (h : 9 ≤ (r-d)^2 + z^2 + t) :
    20 + 13*d ≤ 20*z + 20*t ∧ (100*d ≤ 61 → 1+d ≤ z + t) := by
  have dd := mul_nonneg hd hd
  have dr := mul_nonneg hd (show 0 ≤ r-d by grind)
  have dl := mul_nonneg hd (show 0 ≤ 100*r-282 by grind)
  have aux (a b : R) (hb : 0 < b) (ha : b ≤ a)
      (hh : a^2 ≤ (b*z)^2 + b^2*t) : a ≤ b*z + b*t := by
    have bs := mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ t by grind)
    have bz := mul_nonneg (show 0 ≤ b by grind) hz
    have ht := mul_nonneg (show 0 ≤ b*t by grind) (show 0 ≤ 2*a-b*t-b by
      have := mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ 1-t by grind)
      grind)
    by_cases e : a ≤ b*z + b*t
    · exact e
    have := mul_pos (show 0 < a-b*t-b*z by grind) (show 0 < a-b*t+b*z by grind)
    grind
  constructor
  · apply aux _ _ (by grind) (by grind)
    grind
  · intro small
    have := mul_nonneg hd (show 0 ≤ 61-100*d by grind)
    have h1 := aux (1+d) 1 (by grind) (by grind) (by grind)
    grind

private theorem loss (t z cost : R) (hs : 0 ≤ t) (hz : 90 ≤ 100*z)
    (hu : 100*z ≤ 149) (hc : 0 ≤ cost) (h : 1+cost ≤ z^2+t) :
    100*cost ≤ 249*(z-1) + 132*t := by
  by_cases e : 1 ≤ z
  · have := mul_nonneg (show 0 ≤ z-1 by grind) (show 0 ≤ 149-100*z by grind)
    grind
  · have := mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 100*z-90 by grind)
    grind

private theorem charge (r d t b z a m u : R) (hr : r^2 = 8) (hr' : 282 ≤ 100*r)
    (hd : 0 ≤ d) (hd' : 100*d ≤ 29) (hs : 0 ≤ t)
    (hb : 223 ≤ 100*b) (ha : 60 ≤ 100*a) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hz : 90 ≤ 100*z) (hz' : 100*z ≤ 149)
    (h : 9 + 2*b*m + 2*a*u ≤ (r-d)^2 + z^2 + t) :
    530*d + 446*m + 120*u ≤ 249*(z-1) + 132*t := by
  have := mul_nonneg hd (show 0 ≤ 200*r*2-200*d-1060 by grind)
  have := mul_nonneg hm (show 0 ≤ 100*b-223 by grind)
  have := mul_nonneg hu (show 0 ≤ 100*a-60 by grind)
  have := loss t z (2*r*d-d^2+2*b*m+2*a*u) hs hz hz' (by grind) (by grind)
  grind

/-- Quantitative local rigidity. The total error t absorbs the off-core square. The three losses in colour zero
are grouped by a choice of missing neighbour for each vertex of v. -/
theorem localStability (r d b s w e t : R)
    (he : 0 ≤ e) (ht : t = s^2 + 8*e) (tiny : 1000000*e ≤ 1)
    (a₁ a₂ a₃ z₁ z₂ z₃ m₁ m₂ m₃ u₁ u₂ u₃ v₁ v₂ v₃ : R)
    (hr : r^2 = 8) (hr' : 2825 ≤ 1000*r)
    (hd : 0 ≤ d) (hdr : d ≤ r) (hb : 0 ≤ b) (hw : 0 ≤ w) (rem : r ≤ b+w+d)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃) (miss : w ≤ m₁+m₂+m₃)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (off : s = w+u₁+u₂+u₃+v₁+v₂+v₃) (small : 10*s ≤ 3)
    (h₁ : a₁ ≤ z₁ ∧ z₁ ≤ a₁+s) (h₂ : a₂ ≤ z₂ ∧ z₂ ≤ a₂+s)
    (h₃ : a₃ ≤ z₃ ∧ z₃ ≤ a₃+s) (sum : z₁+z₂+z₃ ≤ 3+d+w)
    (c₀ : 9+2*(a₁*v₁+a₂*v₂+a₃*v₃) ≤ (3+d)^2+e)
    (c₁ : 9+2*b*m₁+2*a₁*u₁ ≤ (r-d)^2+z₁^2+t)
    (c₂ : 9+2*b*m₂+2*a₂*u₂ ≤ (r-d)^2+z₂^2+t)
    (c₃ : 9+2*b*m₃+2*a₃*u₃ ≤ (r-d)^2+z₃^2+t) :
    s ≤ 2800*e ∧ d ≤ 2700*e ∧ 1 ≤ z₁+t ∧ 1 ≤ z₂+t ∧ 1 ≤ z₃+t := by
  have hs : 0 ≤ s := by grind
  have := mul_nonneg hs (show 0 ≤ 3-10*s by grind)
  have sq : 10*s^2 ≤ 3*s := by grind
  have := mul_nonneg hs hs
  have ht0 : 0 ≤ t := by grind
  have ht1 : 1000*t ≤ 91 := by grind
  have aux (a z m u : R) (ha : 0 ≤ a) (hz : a ≤ z) (hm : 0 ≤ m) (hu : 0 ≤ u)
      (h : 9+2*b*m+2*a*u ≤ (r-d)^2+z^2+t) :=
    lower r d t z hr (by grind) hd hdr ht0 ht1 (by grind)
      (by have := mul_nonneg hb hm; have := mul_nonneg ha hu; grind)
  have l₁ := aux _ _ _ _ ha₁ h₁.1 hm₁ hu₁ c₁
  have l₂ := aux _ _ _ _ ha₂ h₂.1 hm₂ hu₂ c₂
  have l₃ := aux _ _ _ _ ha₃ h₃.1 hm₃ hu₃ c₃
  clear aux
  have first : 100*d ≤ 61 := by grind
  have tight : 100*d ≤ 29 := by grind
  have a1 : 60 ≤ 100*a₁ := by grind
  have a2 : 60 ≤ 100*a₂ := by grind
  have a3 : 60 ≤ 100*a₃ := by grind
  have v : 19*(v₁+v₂+v₃) ≤ 100*d+16*e := by
    have := mul_nonneg hd (show 0 ≤ 29-100*d by grind)
    have := mul_nonneg hv₁ (show 0 ≤ 100*a₁-60 by grind)
    have := mul_nonneg hv₂ (show 0 ≤ 100*a₂-60 by grind)
    have := mul_nonneg hv₃ (show 0 ≤ 100*a₃-60 by grind)
    grind

  have q₁ := charge r d t b _ _ _ _ hr (by grind) hd tight ht0 (by grind) a1 hm₁ hu₁ (by grind) (by grind) c₁
  have q₂ := charge r d t b _ _ _ _ hr (by grind) hd tight ht0 (by grind) a2 hm₂ hu₂ (by grind) (by grind) c₂
  have q₃ := charge r d t b _ _ _ _ hr (by grind) hd tight ht0 (by grind) a3 hm₃ hu₃ (by grind) (by grind) c₃
  have combined : 1341*d + 197*w + 120*(u₁+u₂+u₃) ≤ 396*t := by grind
  have total : 120*s ≤ 396*t + 102*e := by grind
  have zero : s ≤ 2800*e := by grind
  grind

end RainbowP5
