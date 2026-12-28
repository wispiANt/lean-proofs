module

public import FixedProof.Scores.SplitC
public import FixedProof.Scores.DriftE

@[expose] public section

/-! The shares of Lemma 42 for one row of offset `0` that is disjoint from a row of offset `l`: `θ = 1/b`, `ω = (r - 2)/(r b)`, up to `O(h + (1 + |l|)/m)`. -/
open Finset

namespace Last.Sc

/-- the ratio of the shares -/
theorem ratio_mean {q x z e : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (hx : |x - q| ≤ e) (hz : |z - q| ≤ e) :
    |z / (1 - x) - q / (1 - q)| ≤ 4 * e := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  have h3 : 13 / 20 ≤ 1 - x := by linarith
  have h4 : 2 / 3 ≤ 1 - q := by linarith
  have h3' : 1 - x ≠ 0 := by linarith
  have h4' : 1 - q ≠ 0 := by linarith
  have hp : 0 < (1 - x) * (1 - q) := mul_pos (by linarith) (by linarith)
  have : z / (1 - x) - q / (1 - q) = ((z - q) * (1 - q) + q * (x - q)) / ((1 - x) * (1 - q)) := by field_simp; ring
  rw [this, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have a1 : |(z - q) * (1 - q) + q * (x - q)| ≤ e * 1 + 1 / 3 * e := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - q)]; gcongr; linarith
    · rw [abs_mul, abs_of_pos q0]; gcongr
  have a2 : 13 / 20 * (2 / 3) ≤ (1 - x) * (1 - q) := by gcongr
  have a3 : 4 * e * (13 / 20 * (2 / 3)) ≤ 4 * e * ((1 - x) * (1 - q)) := by gcongr
  linarith

/-- the variance factor without the finite population term -/
theorem ratio_var {q x z e : ℝ} (q0 : 0 < q) (q3 : q ≤ 1 / 3) (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (hx : |x - q| ≤ e) (hz : |z - q| ≤ e) (z0 : 0 ≤ z) :
    |z * (1 - x - z) / (1 - x) - q * (1 - 2 * q) / (1 - q)| ≤ 3 * e := by
  have m := ratio_mean q0 q3 he0 he hx hz
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  have h3 : 0 < 1 - x := by linarith
  have h4 : 0 < 1 - q := by linarith
  have e1 : z * (1 - x - z) / (1 - x) - q * (1 - 2 * q) / (1 - q) = (z - q) * (1 - z / (1 - x)) - q * (z / (1 - x) - q / (1 - q)) := by
    field_simp; ring
  have c0 : 0 ≤ z / (1 - x) := by positivity
  have c1 : z / (1 - x) ≤ 1 := by rw [div_le_one h3]; linarith
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add (b := e * 1) (d := 1 / 3 * (4 * e)) ?_ ?_).trans (by linarith))
  · rw [abs_mul]; gcongr; rw [abs_le]; constructor <;> linarith
  · rw [abs_mul, abs_of_pos q0]; gcongr

/-- the finite population term -/
theorem ratio_pop {y u e : ℝ} (hy : 13 / 20 ≤ y) (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (u0 : 0 < u) (hu : 1 ≤ e * u) :
    0 < y * u - 1 ∧ |y * u / (y * u - 1) - 1| ≤ 2 * e := by
  have h1 : 13 / 20 * u ≤ y * u := by gcongr
  have h2 : e * u ≤ 1 / 100 * u := by gcongr
  have M1 : 0 < y * u - 1 := by linarith
  refine ⟨M1, ?_⟩
  have M2 := M1.ne'
  rw [show y * u / (y * u - 1) - 1 = 1 / (y * u - 1) by field_simp; ring, abs_of_pos (by positivity), div_le_iff₀ M1]
  have h3 : e * (13 / 20 * u) ≤ e * (y * u) := by gcongr
  linarith

/-- one side with `u` labels, first group `k`, second group `p`, both close to `u/r` -/
theorem share_of {r u k p : ℕ} (hr : 3 ≤ r) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (hu : 1 ≤ e * u) (h1 : |(k : ℝ) - u / r| ≤ e * u) (h2 : |(p : ℝ) - u / r| ≤ e * u) :
    Share u k p (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (6 * e) 3 := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have u0 : (0 : ℝ) < u := by
    by_contra h; have : (u : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this] at hu; linarith
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / r := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q3 : q ≤ 1 / 3 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) r3
  have rq : (r : ℝ) = 1 / q := by rw [hq]; simp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = k / u := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = p / u := ⟨_, rfl⟩
  have kx : (k : ℝ) = x * u := by rw [hx]; field_simp
  have pz : (p : ℝ) = z * u := by rw [hz]; field_simp
  have hx1 : |x - q| ≤ e := by
    rw [show x - q = (k - u / r) / u by rw [hx, hq]; field_simp, abs_div, abs_of_pos u0, div_le_iff₀ u0]; exact h1
  have hz1 : |z - q| ≤ e := by
    rw [show z - q = (p - u / r) / u by rw [hz, hq]; field_simp, abs_div, abs_of_pos u0, div_le_iff₀ u0]; exact h2
  obtain ⟨x1, x2⟩ := abs_le.mp hx1
  obtain ⟨z1, z2⟩ := abs_le.mp hz1
  have t0 : 0 ≤ z := by rw [hz]; positivity
  have ku : k < u := by
    have : (k : ℝ) < u := by rw [kx]; exact mul_lt_of_lt_one_left u0 (by linarith)
    exact_mod_cast this
  have cM : ((u - k : ℕ) : ℝ) = (1 - x) * u := by rw [Nat.cast_sub ku.le, kx]; ring
  have pk : p ≤ u - k := by
    have : (p : ℝ) ≤ (u - k : ℕ) := by rw [pz, cM]; exact mul_le_mul_of_nonneg_right (by linarith) u0.le
    exact_mod_cast this
  have q1 : 1 - q ≠ 0 := by linarith
  have θe : 1 / ((r : ℝ) - 1) = q / (1 - q) := by rw [rq]; field_simp
  have ωe : ((r : ℝ) - 2) / (r * (r - 1)) = q * (1 - 2 * q) / (1 - q) := by rw [rq]; field_simp
  have hy : 13 / 20 ≤ 1 - x := by linarith
  refine ⟨ku, pk, ?_, ?_, ?_⟩
  · rw [cM, pz, θe, mul_div_mul_right _ _ u0.ne']; linarith [ratio_mean q0 q3 he0 he hx1 hz1]
  · obtain ⟨M1, b1⟩ := ratio_pop hy he0 he u0 hu
    have b2 := ratio_var q0 q3 he0 he hx1 hz1 t0
    rw [cM, pz, ωe]
    have y0 : 1 - x ≠ 0 := by linarith
    have e1 : z * u * ((1 - x) * u - z * u) / ((1 - x) * u * ((1 - x) * u - 1)) * ((1 - x) * u / u) =
        z * (1 - x - z) / (1 - x) * ((1 - x) * u / ((1 - x) * u - 1)) := by
      have := M1.ne'
      generalize (1 - x) * u - 1 = D at *
      field_simp
    rw [e1]
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = z * (1 - x - z) / (1 - x) := ⟨_, rfl⟩
    have w0 : 0 ≤ W := by rw [hW]; exact div_nonneg (mul_nonneg t0 (by linarith)) (by linarith)
    have w1 : W ≤ 1 := by
      rw [hW, div_le_one (by linarith)]
      calc z * (1 - x - z) ≤ 1 * (1 - x - z) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := by linarith
    rw [← hW] at b2 ⊢
    rw [show W * ((1 - x) * u / ((1 - x) * u - 1)) - q * (1 - 2 * q) / (1 - q) =
      W * ((1 - x) * u / ((1 - x) * u - 1) - 1) + (W - q * (1 - 2 * q) / (1 - q)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (b := 1 * (2 * e)) ?_ b2).trans (by linarith))
    rw [abs_mul, abs_of_nonneg w0]; gcongr
  · rw [cM]
    calc (u : ℝ) = 1 * u := (one_mul _).symm
      _ ≤ (3 * (1 - x)) * u := mul_le_mul_of_nonneg_right (by linarith) u0.le
      _ = _ := by ring

/-- both sides of `[m]`: a row of offset `l` and a disjoint row of offset `0`, with `e` of order `h + (1 + |l|)/m` -/
theorem shares42 {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) {l : ℤ} (hlm : |(l : ℝ)| ≤ m / (64 * r)) {e : ℝ}
    (he : 2 * h + 2 * (1 + |(l : ℝ)|) / m ≤ e) (he1 : e ≤ 1 / 100) :
    Share m (rank K l) K (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (6 * e) 3 ∧
    Share (n - m) (d - rank K l) (d - K) (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (6 * e) 3 := by
  have r3 := c.r3
  have r0 : (0 : ℝ) < r := by linarith
  have m0 := c.m0'
  have h0 := c.hh
  have η1 := c.η1
  have N0 := c.N0'
  have Nm : (m : ℝ) / 2 ≤ n - m := by
    have h1 : η * m ≤ 1 / 300 * m := by gcongr
    linarith [c.hN]
  have l0 := abs_nonneg (l : ℝ)
  have hl : 2 * (1 + |(l : ℝ)|) ≤ (e - 2 * h) * m := by
    have : 2 * (1 + |(l : ℝ)|) / m ≤ e - 2 * h := by linarith
    rwa [div_le_iff₀ m0] at this
  have e0 : 0 ≤ e - 2 * h := by
    by_contra h'; have := mul_neg_of_neg_of_pos (not_le.mp h') m0; linarith
  have hl' : 1 + |(l : ℝ)| ≤ (e - 2 * h) * (n - m) := by
    have : (e - 2 * h) * (m / 2) ≤ (e - 2 * h) * (n - m) := by gcongr
    linarith
  have tm : (t : ℝ) / r ≤ 2 * h * m := by
    rw [div_le_iff₀ r0]
    calc (t : ℝ) ≤ _ := c.t_le
      _ ≤ (1 + 1) * (r * h) * m := by gcongr; linarith
      _ = _ := by ring
  have tn : ((t : ℝ) + u) / r ≤ 2 * h * (n - m) := by
    rw [div_le_iff₀ r0]
    calc (t : ℝ) + u ≤ _ := c.tu_le
      _ ≤ (1 + 1) * (r * h) * (n - m) := by gcongr; linarith
      _ = _ := by ring
  have t0 : 0 ≤ (t : ℝ) / r := by positivity
  have t0' : 0 ≤ ((t : ℝ) + u) / r := by positivity
  have hK := c.Kr
  have hdK := c.dKr
  obtain ⟨l1, l2⟩ := abs_le.mp (le_refl |(l : ℝ)|)
  have lK : 0 ≤ (K : ℤ) + l := by
    have : |(l : ℝ)| ≤ K := hlm.trans (le_trans (by gcongr; norm_num) c.K_ge)
    have : (0 : ℝ) ≤ K + l := by linarith
    exact_mod_cast this
  have ck : ((rank K l : ℕ) : ℝ) = K + l := by
    have : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; exact Int.toNat_of_nonneg lK
    exact_mod_cast this
  have rd : rank K l ≤ d := (shares c hlm).2.1
  have x1 : 0 ≤ (e - 2 * h) * ((n : ℝ) - m) := by positivity
  have x2 : 0 ≤ (e - 2 * h) * (m : ℝ) := by positivity
  have i1 : e * (m : ℝ) = (e - 2 * h) * m + 2 * h * m := by ring
  have i2 : e * ((n : ℝ) - m) = (e - 2 * h) * (n - m) + 2 * h * (n - m) := by ring
  have x3 : 0 ≤ 2 * h * (m : ℝ) := by positivity
  have x4 : 0 ≤ 2 * h * ((n : ℝ) - m) := by positivity
  refine ⟨share_of c.hr (by linarith) he1 ?_ ?_ ?_, share_of c.hr (by linarith) he1 ?_ ?_ ?_⟩
  · rw [i1]; linarith
  · rw [ck, abs_le, i1]; constructor <;> linarith
  · rw [abs_le, i1]; constructor <;> linarith
  · rw [c.N_cast, i2]; linarith
  · rw [c.N_cast, Nat.cast_sub rd, ck, abs_le, i2]; constructor <;> linarith
  · rw [c.N_cast, Nat.cast_sub c.hKd, abs_le, i2]; constructor <;> linarith

end Last.Sc
