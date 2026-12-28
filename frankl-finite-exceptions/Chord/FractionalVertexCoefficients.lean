module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The exact coefficient checks for the exceptional six-variable vertex.
The coefficients result from expanding the two numerators of
`earlier work on this problem` after the odds substitution. -/

namespace Chord

private noncomputable def vertexPolynomial (coeffs : List (ℕ × ℕ × ℕ)) (u v : ℝ) : ℝ :=
  (coeffs.map fun (i,j,c) => (c : ℝ)*u^i*v^j).sum

private theorem vertexPolynomial_nonneg (coeffs : List (ℕ × ℕ × ℕ)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ vertexPolynomial coeffs u v := by
  unfold vertexPolynomial
  apply List.sum_nonneg
  intro r hr
  obtain ⟨⟨i,j,c⟩, _, rfl⟩ := List.mem_map.mp hr
  positivity

private def vertexCoefficients6 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 560338560), (0, 2, 763836480), (0, 3, 452217600), (0, 4, 90059904),
   (0, 5, 14946048), (0, 6, 16777216), (1, 0, 655890048), (1, 1, 2119862016),
   (1, 2, 2761630848), (1, 3, 1678330368), (1, 4, 360239616), (1, 5, 40909824),
   (1, 6, 62914560), (2, 0, 1102248000), (2, 1, 3166356096), (2, 2, 4031062848),
   (2, 3, 2845850112), (2, 4, 911948544), (2, 5, 127425024), (2, 6, 98304000),
   (3, 0, 932186880), (3, 1, 2374977024), (3, 2, 3167569152), (3, 3, 2969837568),
   (3, 4, 1435193856), (3, 5, 266812416), (3, 6, 81920000), (4, 0, 396809280),
   (4, 1, 980055936), (4, 2, 1606972608), (4, 3, 1988727552), (4, 4, 1186164864),
   (4, 5, 255631104), (4, 6, 38400000), (5, 0, 68024448), (5, 1, 256981248),
   (5, 2, 595423872), (5, 3, 754334208), (5, 4, 440640000), (5, 5, 100800000),
   (5, 6, 9600000), (6, 1, 45349632), (6, 2, 123451776), (6, 3, 116640000),
   (6, 4, 48600000), (6, 5, 10800000), (6, 6, 1000000)]

theorem fractional_vertex_6_numerator {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < ((24 : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))^6 -
      (18 : ℝ)^6*(1+u)^4*(1+v)^2 *
      (1*u^0*v^0 + 4*u^0*v^1 + 6*u^0*v^2 + 4*u^0*v^3 +
      2*u^1*v^0 + 8*u^1*v^1 + 1*u^2*v^0) := by
  have he : ((24 : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))^6 -
      (18 : ℝ)^6*(1+u)^4*(1+v)^2 *
      (1*u^0*v^0 + 4*u^0*v^1 + 6*u^0*v^2 + 4*u^0*v^3 +
      2*u^1*v^0 + 8*u^1*v^1 + 1*u^2*v^0) = 157090752 + vertexPolynomial vertexCoefficients6 u v := by
    simp only [vertexPolynomial, vertexCoefficients6, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (by norm_num) (vertexPolynomial_nonneg _ hu hv)

private def vertexCoefficients8 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1079115264), (0, 2, 1710720000), (0, 3, 1369820160), (0, 4, 554273280),
   (0, 5, 90699264), (1, 0, 1221691776), (1, 1, 4566359808), (1, 2, 6733653120),
   (1, 3, 5021678592), (1, 4, 2027296512), (1, 5, 393030144), (2, 0, 2231672640),
   (2, 1, 7821959040), (2, 2, 10534653504), (2, 3, 7263343872), (2, 4, 3141721728),
   (2, 5, 841487616), (2, 6, 22674816), (3, 0, 2131915520), (3, 1, 6821061120),
   (3, 2, 8206430976), (3, 3, 5331253248), (3, 4, 2818582272), (3, 5, 1064876544),
   (3, 6, 65505024), (4, 0, 1112216640), (4, 1, 3079059840), (4, 2, 3245033664),
   (4, 3, 2270115072), (4, 4, 1687998528), (4, 5, 758906496), (4, 6, 66764736),
   (5, 0, 295126656), (5, 1, 618759936), (5, 2, 589113216), (5, 3, 689845248),
   (5, 4, 661830912), (5, 5, 262766592), (5, 6, 26873856), (6, 0, 29987776),
   (6, 1, 26326656), (6, 2, 39489984), (6, 3, 140431104), (6, 4, 124416000),
   (6, 5, 29859840), (6, 6, 2985984)]

theorem fractional_vertex_8_numerator {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < ((26 : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))^6 -
      (18 : ℝ)^6*(1+u)^4*(1+v)^2 *
      (1*u^0*v^0 + 4*u^0*v^1 + 6*u^0*v^2 + 4*u^0*v^3 +
      1*u^0*v^4 + 2*u^1*v^0 + 8*u^1*v^1 + 12*u^1*v^2 +
      1*u^2*v^0 + 4*u^2*v^1) := by
  have he : ((26 : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))^6 -
      (18 : ℝ)^6*(1+u)^4*(1+v)^2 *
      (1*u^0*v^0 + 4*u^0*v^1 + 6*u^0*v^2 + 4*u^0*v^3 +
      1*u^0*v^4 + 2*u^1*v^0 + 8*u^1*v^1 + 12*u^1*v^2 +
      1*u^2*v^0 + 4*u^2*v^1) = 274903552 + vertexPolynomial vertexCoefficients8 u v := by
    simp only [vertexPolynomial, vertexCoefficients8, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (by norm_num) (vertexPolynomial_nonneg _ hu hv)

end Chord
