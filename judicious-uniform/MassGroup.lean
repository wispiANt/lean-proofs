module

public import CellMass

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w x y l u : ℝ} (P : Data r a b d w)

/-- Subdivide the density enclosure without adding endpoint pairs to
the join. Only the two outermost bounds need rounding after a split. -/
inductive Group : ℝ → ℝ → ℝ → ℝ → Prop where
  | box {x y lo hi l u : ℝ} (h : ∀ v ∈ Icc x y, P.rho v ∈ Icc l u)
      (lower : lo ≤ (coord r a b y-coord r a b x)*l)
      (upper : (coord r a b y-coord r a b x)*u ≤ hi) : Group x y lo hi
  | split {x y z lo hi l₁ l₂ u₁ u₂ : ℝ} (hz : z ∈ Icc x y)
      (left : Group x z l₁ u₁) (right : Group z y l₂ u₂)
      (lower : lo ≤ l₁+l₂) (upper : u₁+u₂ ≤ hi) : Group x y lo hi

theorem group_mass (H : P.Group x y l u) (hx : 0 < x) (h : x ≤ y) (hy : y < 1) :
    P.clock.corrected x - P.clock.corrected y ∈ Icc (1/a*l) (1/a*u) := by
  have hn := (one_div_pos.mpr P.ha).le
  induction H with
  | box hb hl hu =>
    have hv := P.mass_strip hx h hy hb
    exact ⟨(mul_le_mul_of_nonneg_left hl hn).trans hv.1,
      hv.2.trans (mul_le_mul_of_nonneg_left hu hn)⟩
  | split hz _ _ hl hu ih₁ ih₂ =>
    obtain ⟨h1,h2⟩ := ih₁ hx hz.1 (hz.2.trans_lt hy)
    obtain ⟨h3,h4⟩ := ih₂ (hx.trans_le hz.1) hz.2 hy
    constructor
    · linarith only [h1,h3,mul_le_mul_of_nonneg_left hl hn]
    · linarith only [h2,h4,mul_le_mul_of_nonneg_left hu hn]

end AllColours.Bounded.Data
