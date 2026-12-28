module

public import Joined.Last.Avg
public import FixedProof.Last.Setting

@[expose] public section

/-! Assumption (S) in the form in which it is used: numbers `n, t, u, d, m, K, h`, a family, and one small `η`. -/
open Finset

namespace Last

/-- The situation at a pure width with explicit smallness `η`. -/
structure Cut (r n t u d m K : ℕ) (h η : ℝ) (F : Finset (Finset (Fin n))) : Prop where
  hr : 3 ≤ r
  hm : m = t + r * K
  hu : u + n = r * d
  ht : 1 ≤ t
  hd0 : 0 < d
  hdm : d + m ≤ n
  hKd : K ≤ d
  hη : r * η ≤ 1 / 100
  hh : 0 < h
  hhη : h ≤ η
  tm : |(t : ℝ) / m - r * h| ≤ η * (r * h)
  tN : |((t : ℝ) + u) / (n - m) - r * h| ≤ η * (r * h)
  hN : (1 - η) * m ≤ n - m
  large : 1 ≤ η * (h * m)
  sized : Sized d F
  shifted : Shifted F
  feasible : Feasible r t F
  largest : ∀ G : Finset (Finset (Fin n)), Sized d G → Feasible r t G → G.card ≤ F.card
  close : ((symmDiff F (block n d m K)).card : ℝ) ≤ η * (block n d m K).card

theorem Cut.mono {r n t u d m K : ℕ} {h η η' : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F)
    (h1 : η ≤ η') (h2 : r * η' ≤ 1 / 100) : Cut r n t u d m K h η' F := by
  have h0 := c.hh
  exact { c with
    hη := h2, hhη := c.hhη.trans h1, tm := c.tm.trans (by gcongr), tN := c.tN.trans (by gcongr)
    hN := le_trans (by gcongr) c.hN, large := c.large.trans (by gcongr), close := c.close.trans (by gcongr) }

/-- (S) with `η` gives the working form with `4 r η` -/
theorem Situation.Near.cut {r : ℕ} {x : Situation r} {η : ℝ} {K : ℕ} (hx : x.Near η K) (hr : 3 ≤ r)
    (hη : r * (4 * r * η) ≤ 1 / 100) :
    Cut r x.n x.t x.u x.d (x.m K) K x.h (4 * r * η) x.F := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 := x.toData.h_pos
  have η0 : 0 < η := lt_of_lt_of_le h0 hx.small
  have η1 : η ≤ 1 / 100 := by
    by_contra h; push Not at h
    have : (9 : ℝ) ≤ r * r := by nlinarith
    nlinarith
  have w0 := x.toData.w_pos
  have wn := x.toData.w_le
  have hteq := x.toData.t_eq
  have htu := x.toData.tu_eq
  obtain ⟨w1, w2⟩ := abs_le.mp hx.width
  have m0 : (0 : ℝ) < x.m K := by nlinarith
  have hmn : (x.m K : ℝ) ≤ x.n := by exact_mod_cast hx.pure
  have n0 : (0 : ℝ) < x.n := by exact_mod_cast x.toData.n_pos
  have hNpos : 0 < (x.n : ℝ) - x.m K := by nlinarith
  have hrh : 0 < r * x.h := by positivity
  have u1 := x.toData.u_add
  have hη' : 2 * η ≤ 4 * r * η := by nlinarith
  have htm : |(x.t : ℝ) / x.m K - r * x.h| ≤ 2 * η * (r * x.h) := by
    rw [hteq, mul_div_assoc, show r * x.h * (x.w / x.m K) - r * x.h = r * x.h * (x.w / x.m K - 1) by ring, abs_mul,
      abs_of_pos hrh, mul_comm]
    gcongr
    rw [div_sub_one m0.ne', abs_div, abs_of_pos m0, div_le_iff₀ m0, abs_le]
    constructor <;> nlinarith
  have htN : |((x.t : ℝ) + x.u) / (x.n - x.m K) - r * x.h| ≤ 2 * η * (r * x.h) := by
    rw [htu, mul_div_assoc, show r * x.h * ((x.n - x.w) / (x.n - x.m K)) - r * x.h =
      r * x.h * ((x.n - x.w) / (x.n - x.m K) - 1) by ring, abs_mul, abs_of_pos hrh, mul_comm]
    gcongr
    rw [div_sub_one hNpos.ne', abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le]
    constructor <;> nlinarith
  have hmdef : x.m K = x.t + r * K := rfl
  have hdn : (x.d : ℝ) ≤ (1 / 3 + η) * x.n := by
    have h1 := x.toData.p_le
    unfold Data.p at h1; rw [div_le_iff₀ n0] at h1
    refine h1.trans ?_
    have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
    have := hx.small
    gcongr
  have hdm : x.d + x.m K ≤ x.n := by
    have : ((x.d + x.m K : ℕ) : ℝ) ≤ x.n := by push_cast; nlinarith
    exact_mod_cast this
  have hd0 : 0 < x.d := by
    have := x.toData.n_pos; have := x.hd
    rcases Nat.eq_zero_or_pos x.d with h | h
    · rw [h] at this; omega
    · exact h
  refine ⟨hr, hmdef, u1, x.ht, hd0, hdm, ?_, hη, h0, hx.small.trans (by nlinarith), htm.trans (by gcongr),
    htN.trans (by gcongr), by nlinarith, ?_, x.largest.1, x.shifted, x.largest.2.1, x.largest.2.2,
    hx.close.trans (by gcongr; nlinarith)⟩
  · by_contra h; push Not at h
    have : r * x.d < r * K := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  · have h1 := (abs_le.mp htm).2
    have h2 : (x.t : ℝ) / x.m K ≤ 2 * (r * x.h) := by nlinarith
    rw [div_le_iff₀ m0] at h2
    calc (1 : ℝ) ≤ η * x.t := hx.large
      _ ≤ η * (2 * (r * x.h) * x.m K) := by gcongr
      _ ≤ _ := by have : 0 < r * η * (x.h * x.m K) := by positivity
                  nlinarith

namespace Cut
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F)
include c

theorem r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
theorem η0 : 0 < η := c.hh.trans_le c.hhη
theorem η1 : η ≤ 1 / 300 := by have := c.hη; have := c.r3; have := c.η0; nlinarith
theorem m0 : 0 < m := by have := c.hm; have := c.ht; omega
theorem m0' : (0 : ℝ) < m := by exact_mod_cast c.m0
theorem mn : m ≤ n := by have := c.hdm; omega
theorem N0' : (0 : ℝ) < n - m := by have := c.hN; have := c.m0'; have := c.η1; nlinarith
theorem N0 : 0 < n - m := by
  have := c.N0'; have h1 : (m : ℝ) < n := by linarith
  have : m < n := by exact_mod_cast h1
  omega
theorem N_cast : ((n - m : ℕ) : ℝ) = n - m := Nat.cast_sub c.mn
theorem hmr : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
theorem hur : (u : ℝ) + n = r * d := by exact_mod_cast c.hu
/-- `K / m = q - t / (r m)` -/
theorem Kr : (K : ℝ) = m / r - t / r := by have := c.hmr; have := c.r3; field_simp; linarith
/-- `(d - K) / N = q + (t + u) / (r N)` -/
theorem dKr : (d : ℝ) - K = (n - m) / r + (t + u) / r := by
  have := c.hmr; have := c.r3; have := c.hur; field_simp; linarith
theorem t_le : (t : ℝ) ≤ (1 + η) * (r * h) * m := by
  have := (abs_le.mp c.tm).2; rw [← div_le_iff₀ c.m0']; linarith
theorem t_ge : (1 - η) * (r * h) * m ≤ (t : ℝ) := by
  have := (abs_le.mp c.tm).1; rw [← le_div_iff₀ c.m0']; linarith
theorem tu_le : (t : ℝ) + u ≤ (1 + η) * (r * h) * (n - m) := by
  have := (abs_le.mp c.tN).2; rw [← div_le_iff₀ c.N0']; linarith
theorem tu_ge : (1 - η) * (r * h) * (n - m) ≤ (t : ℝ) + u := by
  have := (abs_le.mp c.tN).1; rw [← le_div_iff₀ c.N0']; linarith

end Cut
end Last
