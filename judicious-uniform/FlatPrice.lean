module

public import LateBound

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Large

/-- Use the square-root entropy estimate close to the central split. -/
theorem price_eta {r : ℕ} {L u R z : ℝ} (hL : 32 ≤ L) (hr : L^2 = r)
    (hu : 0 ≤ u) (hR : 0 ≤ R) (hz : r*z ≤ u+1/L)
    (h0 : u = 0 → R ≤ 3*r) (hn : 0 < u → R ≤ 2*r)
    (hh : R * min (u^2) u ≤ 256/9) (hs : u ≤ 1 → R*u ≤ 51/20*L) :
    R*z ≤ 91/20/L ∧ (1 ≤ u → R*z ≤ 30/r) ∧ (u ≤ 1 → R*z*u ≤ 32/r) := by
  have hl : 0 < L := by linarith
  have hr' : 0 < (r:ℝ) := hr ▸ (by positivity : 0 < L^2)
  have hq : 1/L ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hL
  have hz' : R*z*r ≤ R*u + R/L := by
    rw [div_eq_mul_one_div,← mul_add]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hz hR)
  have big (h : 1 ≤ u) : R*z*r ≤ 30 := by
    rw [min_eq_right (by nlinarith : u ≤ u^2)] at hh
    have hR' : R ≤ 256/9 := (le_mul_of_one_le_right hR h).trans hh
    have hx := mul_le_mul hR' hq (by positivity) (by norm_num)
    rw [← div_eq_mul_one_div] at hx
    linarith
  refine ⟨?_,fun h => (le_div_iff₀ hr').mpr (big h),?_⟩
  · apply le_of_mul_le_mul_right _ hr'
    rw [← hr,show 91/20/L*L^2 = 91/20*L by field_simp,hr]
    rcases le_total 1 u with h|h
    · linarith only [big h,hL]
    rcases hu.eq_or_lt with hzero|hpos
    · have h2 : R/L ≤ 3*L := (div_le_iff₀ hl).mpr (by nlinarith [h0 hzero.symm])
      rw [← hzero,mul_zero] at hz'
      linarith
    have h2 : R/L ≤ 2*L := (div_le_iff₀ hl).mpr (by nlinarith [hn hpos])
    linarith only [hs h,hz',h2]
  · intro h
    rw [le_div_iff₀ hr']
    rw [min_eq_left (by nlinarith : u^2 ≤ u)] at hh
    have h2 : R/L*u ≤ 51/20 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hl]
      exact hs h
    nlinarith only [mul_le_mul_of_nonneg_right hz' hu,hh,h2]

variable {r : ℕ} {C : Clock r} {D : Rates} {a b L : ℝ}

/-- Section 5 price and tilt conditions restricted to the part where R is nonzero.
The cutoff z is represented by its survival probability. -/
structure Flat (C : Clock r) (D : Rates) (a b L : ℝ) : Prop where
  ceil : a+b/(r*L) ≤ 67/100
  floor : 4/7 ≤ a
  pos : 0 < b
  sum : a+b = 1
  size : 32 ≤ L
  sq : L^2 = r
  data : ∀ p ∈ Ioo (0:ℝ) 1, D.R p ≠ 0 →
    let u := r * max (a-p) 0 / b
    C.h p = a+b/(r*L) ∧
    (∀ k, 1 ≤ k → k ≤ r-1 → D.z k p = 1-C.h p) ∧
    ratio C D a b p ∈ Icc (0:ℝ) 1 ∧
    ratio C D a b p ≤ 2*Real.exp (-u/4) ∧
    0 ≤ D.R p ∧ (u = 0 → D.R p ≤ 3*r) ∧ (0 < u → D.R p ≤ 2*r) ∧
    D.R p * min (u^2) u ≤ 256/9 ∧ (u ≤ 1 → D.R p*u ≤ 51/20*L)

theorem Flat.late (h : Flat C D a b L) (d : ℕ) (hd : 1 ≤ d) (ht : d ≤ r-1)
    (i : ℕ) (hi : i ≤ r-1-d) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    mult r d i * C.lateRate (division (D.late C b) d (d+i)) d p ≤
      2^r*a^r * lateCap L i := by
  have hl : 0 < L := by linarith [h.size]
  have ha : 0 < a := by linarith [h.floor]
  by_cases hz : D.R p = 0
  · simp only [Clock.lateRate,division,Rates.late,hz,zero_mul,mul_zero,zero_div]
    unfold lateCap
    split_ifs <;> positivity
  obtain ⟨hh,hs,ha',hA,hR,h0,hn,hm,hsq⟩ := h.data p hp hz
  have hu := eta_flat C a b h.size (by omega) h.pos h.sum hp hh
  have hb := h.pos
  have hp' := price_eta h.size h.sq (by positivity) hR hu h0 hn hm hsq
  have hh' : 4/7 ≤ C.h p := by
    rw [hh]
    exact h.floor.trans (le_add_of_nonneg_right (by positivity))
  exact late_bound C D a b ha hd (by omega) hp (hh.le.trans h.ceil) h.size h.sq (hs _ (by omega) (by omega))
    hh' hu hA ha' hR hp'.1 hp'.2.1 (by positivity) hp'.2.2

def rate (C : Clock r) (D : Rates) (b : ℝ) (j : ℕ) (p v : ℝ) :=
  D.density C b j v + D.extra C b j p v

theorem Flat.limits (h : Flat C D a b L) {m : ℝ → ℝ} (hm : Mass C m)
    (reg : ∀ j < r-1, Valid (rate C D b j))
    (nn : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ D.late C b k p)
    (early : ∀ d, 1 ≤ d → d ≤ r-1 → ∀ i ≤ r-1-d, ∀ p ∈ Ioo (0:ℝ) 1,
      ∀ v ∈ Ioo 0 p, mult r d i * charge C d (rate C D b (d+i-1)) p v ≤
        2^r*a^r * earlyCap r L i * m v) :
    ∃ q, Limits C (D.cost C b) (D.late C b) q (2^r*a^r) := by
  have hr : 1024 ≤ r := by
    exact_mod_cast (show (1024:ℝ) ≤ r by nlinarith [h.size,h.sq])
  have ha : 0 < a := by linarith [h.floor]
  exact Large.limits hr h.size (by positivity) hm reg nn early h.late

end AllColours.Large
