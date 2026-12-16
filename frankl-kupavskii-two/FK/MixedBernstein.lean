module
public import FK.MixedMean

@[expose] public section

/-! A degree (3,2) Bernstein certificate for the mixed test. A vertical
segment of a trapezoid has three quadratic control values. Each control
value is cubic as the segment moves across the trapezoid. -/
noncomputable section
namespace FK.Mixed

def interp (s x y : ℝ) := (1-s)*x + s*y

def pol (h a B e y z x : ℝ) :=
  e*(h-(1+a)*y)*(h-(1+a)*z) -
  B*(1-e)*((y+z)/2-y*z-4*h*(1-h)*x)

def val (h a B e r x : ℝ) :=
  pol h a B e (r+(4*h-2)*x) (r+(4*h-2)*x) x

def cube (h a B e f y Y z Z x X : ℝ) : Prop :=
  0 < pol h a B e y z x ∧
  0 < pol h a B f y z x + pol h a B e Y z X + pol h a B e y Z x ∧
  0 < pol h a B e Y Z X + pol h a B f y Z x + pol h a B f Y z X ∧
  0 < pol h a B f Y Z X

def region (h a B e f r R u U : ℝ) : Prop :=
  let y := r+(4*h-2)*u
  let Y := R+(4*h-2)*U
  let z := r+(4*h-2)*(r/2)
  let Z := R+(4*h-2)*(R/2)
  cube h a B e f y Y y Y u U ∧
  cube h a B e f y Y z Z ((u+r/2)/2) ((U+R/2)/2) ∧
  cube h a B e f z Z z Z (r/2) (R/2)

variable {h a B e f r R u U y Y z Z x X s t : ℝ}

theorem interp_exists (hx : u ≤ x) (hx' : x ≤ U) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = interp t u U := by
  rcases eq_or_lt_of_le (hx.trans hx') with he|he
  · exact ⟨0, le_rfl, zero_le_one, by unfold interp; linarith⟩
  have hd := sub_pos.mpr he
  refine ⟨(x-u)/(U-u), div_nonneg (by linarith) hd.le,
    (div_le_one hd).mpr (by linarith),?_⟩
  unfold interp
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem cube_pos (hc : cube h a B e f y Y z Z x X) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 < pol h a B (interp s e f) (interp s y Y) (interp s z Z) (interp s x X) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have eq : pol h a B (interp s e f) (interp s y Y) (interp s z Z) (interp s x X) =
      (1-s)^3 * pol h a B e y z x +
      (1-s)^2*s * (pol h a B f y z x + pol h a B e Y z X + pol h a B e y Z x) +
      (1-s)*s^2 * (pol h a B e Y Z X + pol h a B f y Z x + pol h a B f Y z X) +
      s^3 * pol h a B f Y Z X := by unfold pol interp; ring
  rw [eq]
  rcases hs'.eq_or_lt with he|he
  · rw [he]; simpa using h₃
  have hp := sub_pos.mpr he
  positivity

theorem seg_pos (h₀ : 0 < val h a B e r u)
    (h₁ : 0 < pol h a B e (r+(4*h-2)*u) (r+(4*h-2)*U) ((u+U)/2))
    (h₂ : 0 < val h a B e r U) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < val h a B e r (interp t u U) := by
  have eq : val h a B e r (interp t u U) = (1-t)^2 * val h a B e r u +
      2*t*(1-t)*pol h a B e (r+(4*h-2)*u) (r+(4*h-2)*U) ((u+U)/2) +
      t^2*val h a B e r U := by unfold interp val pol; ring
  rw [eq]
  rcases ht'.eq_or_lt with he|he
  · rw [he]; simpa using h₂
  have hp := sub_pos.mpr he
  positivity

theorem region_pos (hc : region h a B e f r R u U) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : interp s u U ≤ x) (hx' : x ≤ interp s r R / 2) :
    0 < val h a B (interp s e f) (interp s r R) x := by
  obtain ⟨h₀,h₁,h₂⟩ := hc
  have h₀' := cube_pos h₀ hs hs'
  have h₁' := cube_pos h₁ hs hs'
  have h₂' := cube_pos h₂ hs hs'
  obtain ⟨t,ht,ht',rfl⟩ := interp_exists hx hx'
  have hi (v V : ℝ) : interp s (r+(4*h-2)*v) (R+(4*h-2)*V) =
      interp s r R + (4*h-2)*interp s v V := by unfold interp; ring
  have hj : interp s (r/2) (R/2) = interp s r R / 2 := by unfold interp; ring
  have hl : interp s ((u+r/2)/2) ((U+R/2)/2) =
      (interp s u U + interp s r R / 2)/2 := by unfold interp; ring
  rw [hi] at h₀'
  rw [hi,hi,hj,hl] at h₁'
  rw [hi,hj] at h₂'
  exact seg_pos h₀' h₁' h₂' ht ht'

end FK.Mixed
