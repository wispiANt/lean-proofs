module

public import CancellativeFive.Weighted
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact scalar exclusion on at most seventeen vertices. -/

namespace CancellativeFive.Weighted.Signs

noncomputable section

def L : ℝ := (379 / 400) / 3125
def e2 (s : ℝ) := (1 - s) / 2
def e3 (s r : ℝ) := (1 - 3 * s + 2 * r) / 6
def μ (s : ℝ) := 5 * s
def h (s : ℝ) := 1 - 10 * s
def v (s r : ℝ) := r - s ^ 2
def p (b s : ℝ) := b * s - (b - s) ^ 2 / (17 * b - 1)
def q (b s : ℝ) := b ^ 3 + ((s - b ^ 2) * (e2 s - b + b ^ 2) - 60 * L) / (1 - 2 * b)

def G (s r : ℝ) : Prop :=
  100 * L / e3 s r ≤ e2 s - μ s + μ s ^ 2 + 5 * v s r

def J (s r : ℝ) : Prop :=
  100 * L / e2 s + 100 * h s * L / e3 s r - 25 * s * v s r / h s ≤
    3 * e3 s r - 3 * e2 s * μ s + 2 * μ s ^ 2 + 5 * r - 39 / 25 * μ s ^ 3 +
      (11 - 340 * s / 3) * v s r

private def gPoly (s r : ℝ) :=
  e3 s r * (e2 s - μ s + μ s ^ 2 + 5 * v s r) - 100 * L

private def jPoly (s r : ℝ) :=
  h s * e2 s * e3 s r *
    (3 * e3 s r - 3 * e2 s * μ s + 2 * μ s ^ 2 + 5 * r - 39 / 25 * μ s ^ 3 +
      (11 - 340 * s / 3) * v s r) +
    25 * s * v s r * e2 s * e3 s r - 100 * L * h s * (e3 s r + h s * e2 s)

/- Exact certificates. In each interval [a,d], expand the negative of the
polynomial in x = d-s (or s-a). Eliminate negative terms from high to low
using -x^k = (d-a-x)x^(k-1) - (d-a)x^(k-1). -/

private theorem q_lt_p (s : ℝ) (hs : 1 / 17 ≤ s) (ht : s ≤ 77 / 1000) :
    q (47 / 400) s < p (47 / 400) s := by
  let x := 77 / 1000 - s
  let y := s - 1 / 17
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  apply sub_pos.mp
  rw [show p (47 / 400) s - q (47 / 400) s =
    (189469743 + 9802246640000 * x + 15449600000000 * y * x) / 44279424000000 by
      unfold p q e2 L x y
      ring]
  positivity

set_option maxHeartbeats 800000 in
private theorem j_neg (s : ℝ) (hs : 1 / 17 ≤ s) (ht : s ≤ 77 / 1000) :
    jPoly s (p (47 / 400) s) < 0 := by
  let x := 77 / 1000 - s
  let y := s - 1 / 17
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  apply neg_pos.mp
  rw [show -jPoly s (p (47 / 400) s) =
    (7337851251390643183983 + 38137264911754565194701000 * x +
      1240084288963030123215000000 * y * x +
      33231087085582617120000000000 * y * x ^ 2 +
      101192927775423145000000000000 * x ^ 4 +
      581170838878136000000000000000 * x ^ 5 +
      138315854087000000000000000000 * x ^ 6 +
      353689760000000000000000000000 * y * x ^ 6) / 6625308816000000000000000000 by
      unfold jPoly e2 e3 μ h v L p x y
      ring]
  positivity

private theorem gp_neg (s : ℝ) (hs : 77 / 1000 ≤ s) (ht : s ≤ 9 / 100) :
    gPoly s (p (47 / 400) s) < 0 := by
  let x := s - 77 / 1000
  let y := 9 / 100 - s
  have hx : 0 ≤ x := sub_nonneg.mpr hs
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  apply neg_pos.mp
  rw [show -gPoly s (p (47 / 400) s) =
    (24666396507 + 19450675238925000 * x + 190970877021000000 * y * x +
      460360584000000000 * x ^ 3 + 382720000000000000 * x ^ 4) / 76416480000000000 by
      unfold gPoly e2 e3 μ v L p x y
      ring]
  positivity

private theorem gq_neg (s : ℝ) (hs : 77 / 1000 ≤ s) (ht : s ≤ 9 / 100) :
    gPoly s (q (47 / 400) s) < 0 := by
  let x := s - 77 / 1000
  let y := 9 / 100 - s
  have hx : 0 ≤ x := sub_nonneg.mpr hs
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  apply neg_pos.mp
  rw [show -gPoly s (q (47 / 400) s) =
    (793613184064983 + 21070747589794976000 * x + 515060143904512000000 * y * x +
      1363462512640000000000 * x ^ 3 + 838860800000000000000 * x ^ 4) /
      230119833600000000000 by
      unfold gPoly q e2 e3 μ v L x y
      ring]
  positivity

private theorem g_big_neg (s : ℝ) (hs : 9 / 100 ≤ s) (ht : s ≤ 174 / 1000) :
    gPoly s (p (1 / 5) s) < 0 := by
  let x := 174 / 1000 - s
  let y := s - 9 / 100
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  apply neg_pos.mp
  rw [show -gPoly s (p (1 / 5) s) =
    (1073063947 + 640024000 * y + 1259041500000 * y * x +
      8630500000000 * y * x ^ 2 + 2687500000000 * x ^ 4) / 1080000000000 by
      unfold gPoly e2 e3 μ v L p x y
      ring]
  positivity

private theorem propagate_g {s r R : ℝ} (he : 0 < e3 s r) (hr : r ≤ R)
    (hg : G s r) : 0 ≤ gPoly s R := by
  have h3 : e3 s r ≤ e3 s R := by unfold e3; linarith
  have hv : v s r ≤ v s R := by unfold v; linarith
  have hd := div_le_div_of_nonneg_left (by unfold L; norm_num : 0 ≤ 100 * L) he h3
  have hg' : G s R := by
    unfold G at hg ⊢
    linarith only [hd, hg, hv]
  unfold gPoly
  rw [mul_comm (e3 s R)]
  exact sub_nonneg.mpr ((div_le_iff₀ (he.trans_le h3)).mp hg')

private theorem clear_j {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hj : d / b + a * d / c - e / a ≤ f) :
    0 ≤ a * b * c * f + e * b * c - d * a * (c + a * b) := by
  field_simp at hj
  linarith only [hj]

private theorem propagate_j {s r R : ℝ} (hs : 1 / 17 ≤ s) (ht : s ≤ 77 / 1000)
    (he : 0 < e3 s r) (hr : r ≤ R) (hj : J s r) : 0 ≤ jPoly s R := by
  have hh : 0 < h s := by unfold h; linarith
  have hb : 0 < e2 s := by unfold e2; linarith
  have h3 : e3 s r ≤ e3 s R := by unfold e3; linarith
  have hv : v s r ≤ v s R := by unfold v; linarith
  have hd := div_le_div_of_nonneg_left (by unfold L; positivity : 0 ≤ 100 * h s * L) he h3
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 25 * s)) hh.le
  have hn := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 11 - 340 * s / 3)
  have hj' : J s R := by
    unfold J at hj ⊢
    linarith only [hd, hm, hn, hr, h3, hj]
  unfold J at hj'
  rw [show 100 * h s * L = h s * (100 * L) by ring] at hj'
  exact clear_j hh hb (he.trans_le h3) hj'

/-- The two scalar inequalities are incompatible with the moment bounds for
support at most seventeen. -/
theorem exclude17 (s r : ℝ) (hs : 1 / 17 ≤ s) (ht : s ≤ 174 / 1000) (hr : s ^ 2 ≤ r)
    (hg : G s r) (hj : s ≤ 77 / 1000 → J s r) (hp : r ≤ p (1 / 5) s)
    (hb : r ≤ p (47 / 400) s ∨ r ≤ q (47 / 400) s) : False := by
  have he : 0 < e3 s r := by unfold e3; linarith [sq_nonneg s]
  rcases le_total s (77 / 1000) with hu | hu
  · have hpr := hb.elim id (fun hq => hq.trans (q_lt_p s hs hu).le)
    exact (j_neg s hs hu).not_ge (propagate_j hs hu he hpr (hj hu))
  rcases le_total s (9 / 100) with hw | hw
  · rcases hb with hb | hb
    · exact (gp_neg s hu hw).not_ge (propagate_g he hb hg)
    · exact (gq_neg s hu hw).not_ge (propagate_g he hb hg)
  exact (g_big_neg s hw ht).not_ge (propagate_g he hp hg)

end

end CancellativeFive.Weighted.Signs
