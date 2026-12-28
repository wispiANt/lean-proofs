module

public import Mathlib.Algebra.BigOperators.Field
public import Chord.FractionalVertexCoefficients
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chord

noncomputable def fractionalVertexTail (T : ℕ) (p q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 5,
    if 3*i+2*j ≤ T then
      (Nat.choose 2 i : ℝ)*(Nat.choose 4 j : ℝ)*p^i*(1-p)^(2-i)*q^j*(1-q)^(4-j)
    else 0

private noncomputable def vertexOddsSum (T : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 5,
    if 3*i+2*j ≤ T then (Nat.choose 2 i : ℝ)*(Nat.choose 4 j : ℝ)*u^i*v^j else 0

private theorem vertexOddsSum_six (u v : ℝ) :
    vertexOddsSum 6 u v =
      1*u^0*v^0+4*u^0*v^1+6*u^0*v^2+4*u^0*v^3+
        2*u^1*v^0+8*u^1*v^1+1*u^2*v^0 := by
  simp only [vertexOddsSum, Finset.sum_range_succ]
  norm_num [Nat.choose]
  ring

private theorem vertexOddsSum_eight (u v : ℝ) :
    vertexOddsSum 8 u v =
      1*u^0*v^0+4*u^0*v^1+6*u^0*v^2+4*u^0*v^3+1*u^0*v^4+
        2*u^1*v^0+8*u^1*v^1+12*u^1*v^2+1*u^2*v^0+4*u^2*v^1 := by
  simp only [vertexOddsSum, Finset.sum_range_succ]
  norm_num [Nat.choose]
  ring

private theorem fractionalVertexTail_odds (T : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    fractionalVertexTail T (u/(1+u)) (v/(1+v)) =
      vertexOddsSum T u v / ((1+u)^2*(1+v)^4) := by
  have hu₁ : 0 < 1+u := by linarith
  have hv₁ : 0 < 1+v := by linarith
  have he (z : ℝ) (hz : 0 < 1+z) : 1-z/(1+z) = 1/(1+z) := by field_simp; ring
  unfold fractionalVertexTail vertexOddsSum
  simp_rw [Finset.sum_div, he u hu₁, he v hv₁]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : 3*i+2*j ≤ T
  · simp only [ite_eq_left h]
    have hi' : i+(2-i) = 2 := by simp only [Finset.mem_range] at hi; omega
    have hj' : j+(4-j) = 4 := by simp only [Finset.mem_range] at hj; omega
    have ha : (u/(1+u))^i*(1/(1+u))^(2-i) = u^i/(1+u)^2 := by
      rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hi']
    have hb : (v/(1+v))^j*(1/(1+v))^(4-j) = v^j/(1+v)^4 := by
      rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hj']
    calc
      _ = (Nat.choose 2 i : ℝ)*(Nat.choose 4 j : ℝ) *
        ((u/(1+u))^i*(1/(1+u))^(2-i)) *
        ((v/(1+v))^j*(1/(1+v))^(4-j)) := by ring
      _ = _ := by
        rw [ha, hb]
        field_simp [hu₁.ne', hv₁.ne']
  · simp [h]

theorem fractional_vertex_strict {T : ℕ} (hT : T = 6 ∨ T = 8) {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    fractionalVertexTail T p q <
      (1-(2*p+8*q/3-(T : ℝ)/3)/6)^6 := by
  let u := p/(1-p)
  let v := q/(1-q)
  have hu : 0 ≤ u := div_nonneg hp₀ (sub_nonneg.mpr hp₁.le)
  have hv : 0 ≤ v := div_nonneg hq₀ (sub_nonneg.mpr hq₁.le)
  have hu₁ : 0 < 1+u := by linarith
  have hv₁ : 0 < 1+v := by linarith
  have hp : p = u/(1+u) := by dsimp [u]; field_simp [ne_of_gt (sub_pos.mpr hp₁)]; ring
  have hq : q = v/(1+v) := by dsimp [v]; field_simp [ne_of_gt (sub_pos.mpr hq₁)]; ring
  have hb : 1-(2*p+8*q/3-(T : ℝ)/3)/6 =
      ((18+T : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))/(18*(1+u)*(1+v)) := by
    rw [hp, hq]
    field_simp
    ring
  have hn : 0 <
      ((18+T : ℝ)*(1+u)*(1+v)-6*u*(1+v)-8*v*(1+u))^6 -
      (18 : ℝ)^6*(1+u)^4*(1+v)^2*vertexOddsSum T u v := by
    rcases hT with rfl | rfl
    · rw [vertexOddsSum_six, show (18 : ℝ)+(6 : ℕ) = 24 by norm_num]
      exact fractional_vertex_6_numerator hu hv
    · rw [vertexOddsSum_eight, show (18 : ℝ)+(8 : ℕ) = 26 by norm_num]
      exact fractional_vertex_8_numerator hu hv
  rw [hb, hp, hq, fractionalVertexTail_odds T hu hv, div_pow]
  apply (div_lt_div_iff₀ (mul_pos (pow_pos hu₁ _) (pow_pos hv₁ _)) (by positivity)).mpr
  have hs := sub_pos.mp hn
  convert mul_lt_mul_of_pos_right hs (mul_pos (pow_pos hu₁ 2) (pow_pos hv₁ 4)) using 1;
    ring

end Chord
