module

public import Joined.One31.Last

@[expose] public section

namespace One31

/-- the quartic and its tangent at `y ≥ 1/3` -/
theorem tangent {y : ℝ} (hy : 1/3 ≤ y) {f x : ℝ} (hf : f = 0 ∨ f = 1) :
    4.5 * x^2 - 13.5 * x^4 + f * ((1 - 9*y + 54*y^3) * x - (-4.5*y^2 + 40.5*y^4)) ≤ |x| := by
  have e2 : x^2 = |x|^2 := (sq_abs x).symm
  have e4 : x^4 = |x|^4 := by rw [show x^4 = (x^2)^2 by ring, e2]; ring
  have ht : 0 ≤ |x| := abs_nonneg x
  have hx := le_abs_self x
  rw [e2, e4]
  set t := |x|
  rcases hf with h | h <;> rw [h]
  · have : 0 ≤ 13.5 * (t * (t - 1/3)^2 * (t + 2/3)) := by positivity
    norm_num at *; linarith
  · have hd : 0 ≤ 1 - 9*y + 54*y^3 := by
      have : 1 - 9*y + 54*y^3 = 54 * (y - 1/3)^2 * (y + 2/3) + 9 * (y - 1/3) := by ring
      rw [this]
      have : 0 ≤ y - 1/3 := by linarith
      positivity
    have h1 := mul_le_mul_of_nonneg_left hx hd
    have h2 : 0 ≤ (t - y)^2 * (13.5 * (t^2 + 2*t*y) + 13.5 * (3*y^2 - 1/3)) := by
      have : 0 ≤ 3*y^2 - 1/3 := by nlinarith
      have : 0 ≤ y := by linarith
      positivity
    norm_num at *; linarith

/-- the conditions on the parameter `η` of the weight -/
def Fine (h s2 g : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ (1 + η) * s2 ≤ 0.909 * g ∧ ((1 + 1/(4*η*(1+η)))/0.909 - 1) * (h - s2) ≤ 0.23^2

/-- one interval `a h ≤ s2 ≤ qv h` -/
theorem interval {h s2 g L4 a qv y K d E η : ℝ} (hh : 0 ≤ h) (hH : h ≤ 0.076) (hs : 0 ≤ s2)
    (hT : ∀ y, 1/3 ≤ y → 4.5 * s2 - 13.5 * L4 + ((1 - 9*y + 54*y^3) * s2 - (-4.5*y^2 + 40.5*y^4) * h) ≤ 2 * g)
    (hL4 : L4 ≤ ((14/13)^3 * (0.225 - h)^2 + 3 * (14/13)^2 * s2) * s2)
    (h1 : a * h ≤ s2) (h2 : s2 ≤ qv * h) (hy : 1/3 ≤ y) (hη : 0 < η) (hE0 : 0 ≤ E)
    (hK1 : (14/13)^3 * 0.225^2 ≤ K) (hK2 : (14/13)^3 * 0.149^2 + 3 * (14/13)^2 * 0.076 * qv ≤ K)
    (hd : d ≤ 1 - 9*y + 54*y^3) (hE : -4.5*y^2 + 40.5*y^4 ≤ E * a)
    (hG : 2 * (1 + η) ≤ 0.909 * (4.5 - 13.5 * K + d - E))
    (hB : ((1 + 1/(4*η*(1+η)))/0.909 - 1) * (0.076 * (1 - a)) ≤ 0.23^2 ∧ 0 ≤ 1 - a) : Fine h s2 g := by
  refine ⟨η, hη, ?_, ?_⟩
  · have a1 : L4 ≤ K * s2 := by
      refine hL4.trans (mul_le_mul_of_nonneg_right ?_ hs)
      -- the bracket is convex in `h`: compare with its chord
      have b1 : (0.225 - h)^2 ≤ 0.225^2 - h * 0.374 := by norm_num at *; nlinarith
      have b2 : (14/13)^3 * (0.225 - h)^2 + 3 * (14/13)^2 * s2 ≤
          (14/13)^3 * (0.225^2 - h * 0.374) + 3 * (14/13)^2 * (qv * h) := by gcongr
      refine b2.trans ?_
      have b3 : 0 ≤ 1 - h / 0.076 := by
        rw [sub_nonneg, div_le_one (by norm_num)]; exact hH
      have b4 : 0 ≤ h / 0.076 := by positivity
      have b5 := mul_le_mul_of_nonneg_left hK1 b3
      have b6 := mul_le_mul_of_nonneg_left hK2 b4
      norm_num at *; linarith
    have a2 := hT y hy
    have a3 := mul_le_mul_of_nonneg_right hd hs
    have a4 : (-4.5*y^2 + 40.5*y^4) * h ≤ E * s2 := by
      calc _ ≤ E * a * h := mul_le_mul_of_nonneg_right hE hh
        _ = E * (a * h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hE0
    have a5 := mul_le_mul_of_nonneg_right hG hs
    norm_num at *; linarith
  · have a0 : 0 ≤ (1 + 1/(4*η*(1+η)))/0.909 - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by norm_num)]
      have : 0 ≤ 1/(4*η*(1+η)) := by positivity
      norm_num at *; linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ a0) hB.1
    have := mul_le_mul_of_nonneg_right hH hB.2
    linarith

/-- **The ten intervals** (with rounded constants) -/
theorem fine {h s2 g L4 : ℝ} (hh : 0 ≤ h) (hH : h ≤ 0.076) (hs : 0 ≤ s2) (hsh : s2 ≤ h)
    (hT : ∀ y, 1/3 ≤ y → 4.5 * s2 - 13.5 * L4 + ((1 - 9*y + 54*y^3) * s2 - (-4.5*y^2 + 40.5*y^4) * h) ≤ 2 * g)
    (hL4 : L4 ≤ ((14/13)^3 * (0.225 - h)^2 + 3 * (14/13)^2 * s2) * s2) : Fine h s2 g := by
  rcases le_total s2 (0.327 * h) with h0 | h0
  · exact interval (a := 0) (qv := 0.327) (y := 1/3) (K := 0.1142) (d := 0) (E := 0) (η := 0.3445) hh hH hs hT hL4 (by linarith) h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.392 * h) with h1 | h1
  · exact interval (a := 0.327) (qv := 0.392) (y := 1/3) (K := 0.13139) (d := 0) (E := 0) (η := 0.239) hh hH hs hT hL4 h0 h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.419 * h) with h2 | h2
  · exact interval (a := 0.392) (qv := 0.419) (y := 49/125) (K := 0.13853) (d := 0.7247) (E := 0.6756) (η := 0.2175) hh hH hs hT hL4 h1 h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.441 * h) with h3 | h3
  · exact interval (a := 0.419) (qv := 0.441) (y := 419/1000) (K := 0.14435) (d := 1.2012) (E := 1.0937) (η := 0.2084) hh hH hs hT hL4 h2 h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.464 * h) with h4 | h4
  · exact interval (a := 0.441) (qv := 0.464) (y := 441/1000) (K := 0.15043) (d := 1.6623) (E := 1.4891) (η := 0.2009) hh hH hs hT hL4 h3 h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.493 * h) with h5 | h5
  · exact interval (a := 0.464) (qv := 0.493) (y := 58/125) (K := 0.1581) (d := 2.2184) (E := 1.9579) (η := 0.1935) hh hH hs hT hL4 h4 h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.538 * h) with h6 | h6
  · exact interval (a := 0.493) (qv := 0.538) (y := 493/1000) (K := 0.16999) (d := 3.0334) (E := 2.6344) (η := 0.1835) hh hH hs hT hL4 h5 h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.626 * h) with h7 | h7
  · exact interval (a := 0.538) (qv := 0.626) (y := 269/500) (K := 0.19326) (d := 4.5669) (E := 3.8857) (η := 0.169) hh hH hs hT hL4 h6 h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total s2 (0.873 * h) with h8 | h8
  · exact interval (a := 0.626) (qv := 0.873) (y := 313/500) (K := 0.25858) (d := 8.6129) (E := 7.1183) (η := 0.1379) hh hH hs hT hL4 h7 h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact interval (a := 0.873) (qv := 1.0) (y := 873/1000) (K := 0.29216) (d := 29.0712) (E := 23.0178) (η := 2.0038) hh hH hs hT hL4 h8 (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end One31
