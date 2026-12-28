module

public import FixedProof.Corner.CubeLim
public import FixedProof.Critical.Ratio
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-! **Theorem 8 (b).** `log F_M'` is concave on `(-1, M)`. With `a = x + 1`, `b = M - x` the finite sums satisfy
`Kn / beta a b = Γ(M+1) q^a (1-q)^b / (Γ(a+1) Γ(b+1)) · ∑ (b · a/(a+k) · R + a · b/(b+k) · R')`. Every summand is a
product of an increasing concave and a decreasing affine function (or conversely), so the sum is concave in `a`. The limit
`n → ∞` is concave and positive, and `1/Γ` is log concave. -/
open MeasureTheory Set Filter Critical ProbabilityTheory
open scoped Topology
namespace Corner.Cube
noncomputable section
variable {q : ℝ} {M n : ℕ}

/-- `(N - a) a / (a + k)` is concave. -/
theorem term_concave {N k : ℝ} (hk : 0 ≤ k) : ConcaveOn ℝ (Ioo 0 N) fun a => (N-a)*(a/(a+k)) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have x0 := hx.1; have y0 := hy.1
  have xN : 0 < N - x := sub_pos.mpr hx.2
  have yN : 0 < N - y := sub_pos.mpr hy.2
  have h1 : 0 < x+k := by linarith
  have h2 : 0 < y+k := by linarith
  have m0 : 0 < s*(x+k)+t*(y+k) := by
    rcases hs.eq_or_lt with h | h
    · have : t = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h h1; have := mul_nonneg ht h2.le; linarith
  have e : s*x+t*y+k = s*(x+k)+t*(y+k) := by linear_combination -k*hst
  have key : (N-(s*x+t*y))*((s*x+t*y)/(s*x+t*y+k)) - (s*((N-x)*(x/(x+k)))+t*((N-y)*(y/(y+k)))) =
      s*t*k*(N+k)*(x-y)^2/((x+k)*(y+k)*(s*(x+k)+t*(y+k))) := by
    rw [e]
    obtain rfl : t = 1-s := by linarith
    have := h1.ne'; have := h2.ne'; have := m0.ne'
    field_simp
    ring
  have : 0 ≤ s*t*k*(N+k)*(x-y)^2/((x+k)*(y+k)*(s*(x+k)+t*(y+k))) := by
    have : 0 < N+k := by linarith
    positivity
  linarith

/-- the concave factor -/
def sumH (M n : ℕ) (q a : ℝ) : ℝ := ∑ k ∈ Finset.range n,
  (R M k q*((((M:ℝ)+1)-a)*(a/(a+k))) + R M k (1-q)*(a*(((M:ℝ)+1-a)/((M:ℝ)+1-a+k))))

theorem sumH_concave (hq : 0 < q) (hq1 : q < 1) : ConcaveOn ℝ (Ioo 0 ((M:ℝ)+1)) (sumH M n q) := by
  unfold sumH
  induction n with
  | zero => simpa using concaveOn_const (𝕜 := ℝ) (0:ℝ) (convex_Ioo (0:ℝ) ((M:ℝ)+1))
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine ih.add (ConcaveOn.add ?_ ?_)
    · exact (term_concave n.cast_nonneg).smul (R_nonneg hq hq1)
    · refine ConcaveOn.smul (R_nonneg (M := M) (k := n) (show 0 < 1-q by linarith) (by linarith)) ?_
      have t := term_concave (N := (M:ℝ)+1) (k := n) n.cast_nonneg
      refine ⟨convex_Ioo _ _, fun x hx y hy s t' hs ht hst => ?_⟩
      have := t.2 (show (M:ℝ)+1-x ∈ Ioo 0 ((M:ℝ)+1) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
        (show (M:ℝ)+1-y ∈ Ioo 0 ((M:ℝ)+1) from ⟨by linarith [hy.2],by linarith [hy.1]⟩) hs ht hst
      have e : s*((M:ℝ)+1-x)+t'*((M:ℝ)+1-y) = (M:ℝ)+1-(s*x+t'*y) := by linear_combination ((M:ℝ)+1)*hst
      simp only [smul_eq_mul, e, sub_sub_cancel] at this ⊢
      exact this

theorem Kn_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = M+1) :
    Kn M n a b q / beta a b =
      Real.Gamma ((M:ℝ)+1) * (q^a*(1-q)^b) / (Real.Gamma (a+1)*Real.Gamma (b+1)) * sumH M n q a := by
  have g1 := (Real.Gamma_pos_of_pos ha).ne'
  have g2 := (Real.Gamma_pos_of_pos hb).ne'
  have g3 := (Real.Gamma_pos_of_pos (show 0 < (M:ℝ)+1 by positivity)).ne'
  have eb : (M:ℝ)+1-a = b := by linarith
  unfold Kn beta sumH
  rw [Real.Gamma_add_one ha.ne', Real.Gamma_add_one hb.ne', hab, eb]
  have : ∑ k ∈ Finset.range n, (R M k q*(b*(a/(a+k))) + R M k (1-q)*(a*(b/(b+k)))) =
      a*b*∑ k ∈ Finset.range n, (R M k q/(a+k) + R M k (1-q)/(b+k)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  have := ha.ne'; have := hb.ne'
  field_simp

/-- the positive log concave factor -/
def fac (M : ℕ) (q a : ℝ) : ℝ :=
  Real.Gamma ((M:ℝ)+1) * (q^a*(1-q)^((M:ℝ)+1-a)) / (Real.Gamma (a+1)*Real.Gamma ((M:ℝ)+1-a+1))

theorem fac_pos (hq : 0 < q) (hq1 : q < 1) {a : ℝ} (ha : a ∈ Ioo 0 ((M:ℝ)+1)) : 0 < fac M q a := by
  have := Real.Gamma_pos_of_pos (show 0 < a+1 by linarith [ha.1])
  have := Real.Gamma_pos_of_pos (show 0 < (M:ℝ)+1-a+1 by linarith [ha.2])
  have := Real.Gamma_pos_of_pos (show 0 < (M:ℝ)+1 by positivity)
  have := Real.rpow_pos_of_pos hq a
  have := Real.rpow_pos_of_pos (show 0 < 1-q by linarith) ((M:ℝ)+1-a)
  unfold fac; positivity

theorem rate_lim (hq : 0 < q) (hq1 : q < 1) {a : ℝ} (ha : a ∈ Ioo 0 ((M:ℝ)+1)) :
    Tendsto (fun n => sumH M n q a) atTop (𝓝 (rate q M (a-1) / fac M q a)) := by
  have h := (Kn_lim (M := M) (x := a-1) hq hq1 (by linarith [ha.1]) (by linarith [ha.2])).div_const
    (fac M q a * beta a ((M:ℝ)+1-a))
  have B := beta_pos ha.1 (show 0 < (M:ℝ)+1-a by linarith [ha.2])
  have f := fac_pos hq hq1 ha
  rw [sub_add_cancel, show (M:ℝ)-(a-1) = M+1-a by ring] at h
  refine (h.congr fun n => ?_).trans (le_of_eq ?_)
  · have := Kn_eq (M := M) (n := n) (q := q) ha.1 (show 0 < (M:ℝ)+1-a by linarith [ha.2]) (by ring)
    rw [show Real.Gamma ((M:ℝ)+1) * (q^a*(1-q)^((M:ℝ)+1-a)) / (Real.Gamma (a+1)*Real.Gamma ((M:ℝ)+1-a+1)) = fac M q a from rfl,
      div_eq_iff B.ne'] at this
    rw [this]; field_simp
  · congr 1
    unfold rate; field_simp

/-- **Theorem 8 (b).** The logarithm of the derivative of `x ↦ Pr(Beta(x+1, M-x) ≥ q)` is concave on `(-1, M)`. -/
theorem log_rate_concave (hq : 0 < q) (hq1 : q < 1) :
    ConcaveOn ℝ (Ioo (-1) (M:ℝ)) fun x => Real.log (rate q M x) := by
  -- first in the variable `a = x + 1`
  have H : ConcaveOn ℝ (Ioo 0 ((M:ℝ)+1)) fun a => rate q M (a-1) / fac M q a := by
    refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst => ?_⟩
    have hz := (convex_Ioo (0:ℝ) ((M:ℝ)+1)) hx hy hs ht hst
    exact le_of_tendsto_of_tendsto' (((rate_lim hq hq1 hx).const_smul s).add ((rate_lim hq hq1 hy).const_smul t))
      (rate_lim hq hq1 hz) fun n => (sumH_concave (n := n) hq hq1).2 hx hy hs ht hst
  have Hpos : ∀ a ∈ Ioo 0 ((M:ℝ)+1), 0 < rate q M (a-1) / fac M q a := fun a ha =>
    div_pos (rate_pos hq hq1 (by linarith [ha.1]) (by linarith [ha.2])) (fac_pos hq hq1 ha)
  have L1 : ConcaveOn ℝ (Ioo 0 ((M:ℝ)+1)) fun a => Real.log (rate q M (a-1) / fac M q a) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst => ?_⟩
    have hz := (convex_Ioo (0:ℝ) ((M:ℝ)+1)) hx hy hs ht hst
    have c := strictConcaveOn_log_Ioi.concaveOn.2 (Hpos x hx) (Hpos y hy) hs ht hst
    refine c.trans (Real.log_le_log ?_ (H.2 hx hy hs ht hst))
    exact (convex_Ioi (0:ℝ)) (Hpos x hx) (Hpos y hy) hs ht hst
  have G := Real.convexOn_log_Gamma
  have L2 : ConcaveOn ℝ (Ioo 0 ((M:ℝ)+1)) fun a => Real.log (fac M q a) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst => ?_⟩
    have hz := (convex_Ioo (0:ℝ) ((M:ℝ)+1)) hx hy hs ht hst
    have ex : ∀ a ∈ Ioo 0 ((M:ℝ)+1), Real.log (fac M q a) = Real.log (Real.Gamma ((M:ℝ)+1)) + (a*Real.log q +
        ((M:ℝ)+1-a)*Real.log (1-q)) - (Real.log (Real.Gamma (a+1)) + Real.log (Real.Gamma ((M:ℝ)+1-a+1))) := fun a ha => by
      have p1 := Real.Gamma_pos_of_pos (show 0 < a+1 by linarith [ha.1])
      have p2 := Real.Gamma_pos_of_pos (show 0 < (M:ℝ)+1-a+1 by linarith [ha.2])
      have p3 := Real.Gamma_pos_of_pos (show 0 < (M:ℝ)+1 by positivity)
      have hp : 0 < 1-q := by linarith
      have p4 := Real.rpow_pos_of_pos hq a
      have p5 := Real.rpow_pos_of_pos hp ((M:ℝ)+1-a)
      unfold fac
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul p3.ne' (by positivity), Real.log_mul p4.ne' p5.ne',
        Real.log_mul p1.ne' p2.ne', Real.log_rpow hq, Real.log_rpow hp]
    simp only
    rw [ex x hx, ex y hy, ex _ hz]
    have c1 := G.2 (show x+1 ∈ Ioi (0:ℝ) by simp; linarith [hx.1]) (show y+1 ∈ Ioi (0:ℝ) by simp; linarith [hy.1]) hs ht hst
    have c2 := G.2 (show (M:ℝ)+1-x+1 ∈ Ioi (0:ℝ) by simp; linarith [hx.2]) (show (M:ℝ)+1-y+1 ∈ Ioi (0:ℝ) by simp; linarith [hy.2]) hs ht hst
    simp only [smul_eq_mul, Function.comp_apply] at c1 c2 ⊢
    rw [show s*(x+1)+t*(y+1) = s*x+t*y+1 by linear_combination hst] at c1
    rw [show s*((M:ℝ)+1-x+1)+t*((M:ℝ)+1-y+1) = (M:ℝ)+1-(s*x+t*y)+1 by linear_combination ((M:ℝ)+2)*hst] at c2
    have e : t = 1-s := by linarith
    subst e
    linarith
  have L := L1.add L2
  refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have sh : ∀ z ∈ Ioo (-1) (M:ℝ), z+1 ∈ Ioo 0 ((M:ℝ)+1) := fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hz := (convex_Ioo (-1:ℝ) M) hx hy hs ht hst
  have c := L.2 (sh x hx) (sh y hy) hs ht hst
  have ex : ∀ z ∈ Ioo (-1) (M:ℝ), Real.log (rate q M (z+1-1) / fac M q (z+1)) + Real.log (fac M q (z+1)) = Real.log (rate q M z) := fun z hz => by
    have f := fac_pos hq hq1 (sh z hz)
    have r := rate_pos hq hq1 hz.1 hz.2
    rw [add_sub_cancel_right, Real.log_div r.ne' f.ne']; ring
  simp only [Pi.add_apply] at c
  rw [ex x hx, ex y hy, show s • (x+1) + t • (y+1) = (s • x + t • y)+1 by simp only [smul_eq_mul]; linear_combination hst, ex _ hz] at c
  exact c
end
end Corner.Cube
