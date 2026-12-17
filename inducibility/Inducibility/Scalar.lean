module
public import Inducibility.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Inducibility.Model
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Inducibility.Scalar
open Finset Set
variable {t : ℕ} {x y : ℝ}

def endpoint (t : ℕ) : ℝ := 1 / (↑(t-2 : ℕ) : ℝ)
def g (t : ℕ) (x : ℝ) := 1/x - ∑ i ∈ range (t-1), (i:ℝ)/(1-i*x)

lemma factor (ht : 3 ≤ t) (hx : x ∈ Ioo 0 (endpoint t)) {i : ℕ}
    (hi : i ∈ range (t-1)) : 0 < 1 - i*x := by
  rw [Finset.mem_range] at hi
  have hn : 0 < (↑(t-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t-2 by omega)
  have hu := (lt_div_iff₀ hn).mp hx.2
  have hie : (i : ℝ) ≤ ↑(t-2 : ℕ) := by exact_mod_cast (show i ≤ t-2 by omega)
  nlinarith [hx.1]

lemma Fpos (ht : 3 ≤ t) (hx : x ∈ Ioo 0 (endpoint t)) : 0 < F t x :=
  mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (show 2 ≤ t by omega)) hx.1)
    (prod_pos fun _ h => factor ht hx h)

lemma cont (t : ℕ) : Continuous (F t) := by unfold F; fun_prop

lemma prodDeriv (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < 1-(i:ℝ)*x) :
    HasDerivAt (fun z : ℝ => ∏ i ∈ s, (1-(i:ℝ)*z))
      (-(∏ i ∈ s, (1-(i:ℝ)*x)) * ∑ i ∈ s, (i:ℝ)/(1-i*x)) x := by
  induction s using Finset.induction_on with
  | empty => simp; exact hasDerivAt_const _ _
  | @insert a s ha ih =>
    simp only [prod_insert ha, sum_insert ha]
    have hi := ih fun i h => hs i (mem_insert_of_mem h)
    have he := ((hasDerivAt_id' x).const_mul (a:ℝ)).const_sub 1
    convert he.mul hi using 1
    have hh := (hs a (mem_insert_self _ _)).ne'
    rw [mul_add, ← mul_div_assoc]
    field_simp

lemma derivF (ht : 3 ≤ t) (hx : x ∈ Ioo 0 (endpoint t)) :
    HasDerivAt (F t) (F t x * g t x) x := by
  have hi := prodDeriv (range (t-1)) (fun _ h => factor ht hx h)
  convert ((hasDerivAt_id' x).const_mul (t.choose 2 : ℝ)).mul hi using 1
  · rfl
  unfold F g
  have h := hx.1.ne'
  rw [mul_sub, ← mul_div_assoc]
  field_simp
  ring

structure Opt (t : ℕ) (x : ℝ) : Prop where
  mem : x ∈ Ioo 0 (endpoint t)
  max : IsMaxOn (F t) (Icc 0 (endpoint t)) x
  root : g t x = 0

theorem exists_opt (ht : 3 ≤ t) : ∃ x, Opt t x := by
  have hn : 0 < (↑(t-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t-2 by omega)
  have he : 0 < endpoint t := one_div_pos.mpr hn
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he.le) (cont t).continuousOn
  have hmid : endpoint t / 2 ∈ Ioo 0 (endpoint t) := ⟨by linarith, by linarith⟩
  have hp := (Fpos ht hmid).trans_le (hm (Ioo_subset_Icc_self hmid))
  have hx' : x ∈ Ioo 0 (endpoint t) := by
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [F] at hp
    · intro heq
      have hz : F t (endpoint t) = 0 := by
        unfold F
        rw [prod_eq_zero (Finset.mem_range.mpr (show t-2 < t-1 by omega)), mul_zero]
        unfold endpoint
        field_simp
        ring
      rw [heq, hz] at hp
      exact lt_irrefl _ hp
  have hl : IsLocalMax (F t) x := hm.isLocalMax (Icc_mem_nhds hx'.1 hx'.2)
  exact ⟨x,hx',hm,(mul_eq_zero.mp (hl.hasDerivAt_eq_zero (derivF ht hx'))).resolve_left hp.ne'⟩

lemma anti (ht : 3 ≤ t) : StrictAntiOn (g t) (Ioo 0 (endpoint t)) := by
  intro x hx y hy hxy
  unfold g
  refine (fun {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) => (show a-d < b-c by linarith)) (one_div_lt_one_div_of_lt hx.1 hxy) ?_
  refine sum_le_sum fun i hi => div_le_div_of_nonneg_left (by positivity) (factor ht hy hi) ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem increasing (ht : 3 ≤ t) (h : Opt t x) : StrictMonoOn (F t) (Icc 0 x) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont t).continuousOn
  rw [interior_Icc]
  intro y hy
  have hym : y ∈ Ioo 0 (endpoint t) := ⟨hy.1, hy.2.trans h.mem.2⟩
  rw [(derivF ht hym).deriv]
  exact mul_pos (Fpos ht hym) (h.root ▸ anti ht hym h.mem hy.2 : 0 < g t y)

def m (t : ℕ) : ℝ := ∑ i ∈ range (t-1), (i:ℝ)

lemma m_formula (ht : 3 ≤ t) : m t * 2 = ((t : ℝ)-1)*(t-2) := by
  unfold m
  rw [← Nat.cast_sum, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, sum_range_id_mul_two,
    Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [Nat.cast_sub (by omega)]
  simp
  left; ring

lemma root_sum (h : Opt t x) : 1/x = ∑ i ∈ range (t-1), (i : ℝ)/(1-i*x) :=
  sub_eq_zero.mp h.root

theorem location (ht : 3 ≤ t) (h : Opt t x) :
    m t ≤ 1/x ∧ 1/x ≤ m t + t - 2 := by
  constructor
  · rw [root_sum h]
    apply sum_le_sum
    intro i hi
    rw [le_div_iff₀ (factor ht h.mem hi)]
    nlinarith [mul_nonneg (sq_nonneg (i:ℝ)) h.mem.1.le]
  · have hl : (1/x) * (1-((t:ℝ)-2)*x) ≤ m t := by
      rw [root_sum h, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (factor ht h.mem hi)]
      have hi' : (i:ℝ) + 2 ≤ t := by
        rw [Finset.mem_range] at hi
        exact_mod_cast (show i + 2 ≤ t by omega)
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) h.mem.1.le) _) (by positivity)
    rw [mul_sub, mul_one, ← mul_assoc, mul_right_comm, one_div_mul_cancel h.mem.1.ne'] at hl
    linarith

theorem comparison (ht : 3 ≤ t) (h : Opt t x) {q : ℕ} (hq : 1/x ≤ q) :
    F t (1/((q:ℝ)+1)) < F t (1/(q:ℝ)) := by
  have hq' := (one_div_pos.mpr h.mem.1).trans_le hq
  have hl := one_div_lt_one_div_of_lt hq' (lt_add_one _)
  have hu := one_div_le_one_div_of_le (one_div_pos.mpr h.mem.1) hq
  rw [one_div_one_div] at hu
  exact increasing ht h ⟨by positivity, hl.le.trans hu⟩ ⟨by positivity, hu⟩ hl

lemma bigm (ht : 8 ≤ t) : 2*(t:ℝ) ≤ m t := by
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [m_formula (show 3 ≤ t by omega)]

lemma small_factor (ht : 8 ≤ t) (h : Opt t x) {i : ℕ} (hi : i ∈ range (t-1)) :
    (i:ℝ)*x ≤ 1/2 := by
  have hm := (bigm ht).trans (location (by omega) h).1
  rw [le_div_iff₀ h.mem.1] at hm
  rw [Finset.mem_range] at hi
  have hi' : (i:ℝ) ≤ t := by exact_mod_cast (show i ≤ t by omega)
  nlinarith [h.mem.1]

lemma g_bound (ht : 8 ≤ t) (h : Opt t x) (hy : 0 < y) (hyx : y ≤ x) :
    g t y ≤ 2 * (1/y - 1/x) := by
  have hyd : y ∈ Ioo 0 (endpoint t) := ⟨hy, hyx.trans_lt h.mem.2⟩
  have hu : 1/x - (∑ i ∈ range (t-1), (i:ℝ)/(1-i*y)) ≤ (1/x) * ((x-y)/y) := by
    rw [root_sum h, ← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have ha := factor (by omega) hyd hi
    have hb := factor (by omega) h.mem hi
    have hc := small_factor ht h hi
    field_simp
    have hiy : (i:ℝ)*y ≤ 1/2 := (mul_le_mul_of_nonneg_left hyx (by positivity)).trans hc
    linear_combination mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hyx))
      (show 0 ≤ 1-2*i*y by linarith)
  have hx := h.mem.1
  rw [show 1/x*((x-y)/y) = 1/y - 1/x by field_simp] at hu
  unfold g
  linarith

lemma F_bound (ht : 8 ≤ t) (h : Opt t x) (hy : 0 < y) (hyx : y ≤ x) :
    F t y ≤ 2 := by
  have he : (t.choose 2 : ℝ) = m t + ↑(t-1 : ℕ) := by
    unfold m
    rw [← Nat.cast_sum, ← Nat.cast_add, ← sum_range_succ, Nat.sub_add_cancel (by omega),
      sum_range_id, Nat.choose_two_right]
  have hu : (t.choose 2 : ℝ) ≤ 2*m t := by
    rw [he, Nat.cast_sub (by omega), Nat.cast_one]
    linarith [bigm ht, Nat.cast_nonneg (α := ℝ) t]
  have hm := (location (by omega) h).1
  rw [le_div_iff₀ h.mem.1] at hm
  have hp : ∏ i ∈ range (t-1), (1-(i:ℝ)*y) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (factor (by omega)
      (show y ∈ Ioo 0 (endpoint t) from ⟨hy,hyx.trans_lt h.mem.2⟩) hi).le)
      (fun i _ => sub_le_self _ (by positivity))
  unfold F
  calc
    _ ≤ (t.choose 2 : ℝ)*y*1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 2 := by
      rw [mul_one]
      have hx := h.mem.1
      nlinarith [mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg (α := ℝ) (t.choose 2))]

theorem slope (ht : 8 ≤ t) (h : Opt t x) {z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ x) :
    F t z - F t y ≤ 4 * (1/y - 1/x) * (z-y) := by
  rcases hyz.eq_or_lt with rfl|hlt
  · simp
  have hd (w : ℝ) (hw : w ∈ Ioo y z) := derivF (by omega)
    (show w ∈ Ioo 0 (endpoint t) from
      ⟨hy.trans hw.1, hw.2.trans (hz.trans_lt h.mem.2)⟩)
  obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope (F t) hlt (cont t).continuousOn
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
  rw [← div_le_iff₀ (sub_pos.mpr hlt), ← he, (hd w hw).deriv]
  have hw0 := hy.trans hw.1
  have hwx := hw.2.le.trans hz
  have hgp := (g_bound ht h hw0 hwx).trans
    (show 2 * (1/w - 1/x) ≤ 2 * (1/y - 1/x) by linarith [one_div_le_one_div_of_le hy hw.1.le])
  have hfp := Fpos (by omega) (show w ∈ Ioo 0 (endpoint t) from ⟨hw0,hwx.trans_lt h.mem.2⟩)
  have hg := sub_nonneg.mpr (one_div_le_one_div_of_le hy (hyz.trans hz))
  nlinarith [mul_le_mul_of_nonneg_left hgp hfp.le,
    mul_le_mul_of_nonneg_right (F_bound ht h hw0 hwx) hg]

theorem gap (ht : 8 ≤ t) (h : Opt t x) (hy : 0 < y) (hyx : y ≤ x) :
    F t x - F t y ≤ 64 * (1/y - 1/x)^2 / (t:ℝ)^4 := by
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hx := h.mem.1
  have hl : (t:ℝ)^2/4 ≤ 1/x := by
    apply le_trans _ (location (by omega) h).1
    nlinarith [m_formula (show 3 ≤ t by omega)]
  rw [le_div_iff₀ hx] at hl
  have hu : x ≤ 4/(t:ℝ)^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hxy := mul_le_mul hu (hyx.trans hu) hy.le (by positivity)
  have hg := sub_nonneg.mpr (one_div_le_one_div_of_le hy hyx)
  apply (slope ht h hy hyx le_rfl).trans
  rw [show x-y = (1/y-1/x)*(x*y) by field_simp]
  convert mul_le_mul_of_nonneg_left hxy (show 0 ≤ 4 * (1/y-1/x)^2 by positivity) using 1 <;> ring

theorem local_bound (ht : 8 ≤ t) (h : Opt t x) {q K : ℝ}
    (hq : 1/x + 1 ≤ q) (hk : q ≤ 1/x + K) (hy : 0 < y) (hnear : |1/y-q| ≤ 1/2) :
    F t y ≤ F t (1/q) + 4*K*|y-1/q| := by
  have hx := h.mem.1
  have hq' : 0 < q := by linarith [one_div_pos.mpr hx]
  have hk' : 0 ≤ K := by linarith
  have hqx := one_div_le_one_div_of_le (one_div_pos.mpr hx) (show 1/x ≤ q by linarith)
  have hyx := one_div_le_one_div_of_le (one_div_pos.mpr hx)
    (show 1/x ≤ 1/y by linarith [(abs_le.mp hnear).1])
  simp only [one_div_one_div] at hqx hyx
  rcases le_total y (1/q) with hlo|hhi
  · exact le_add_of_le_of_nonneg ((increasing (by omega) h).monotoneOn
      ⟨hy.le,hyx⟩ ⟨by positivity,hqx⟩ hlo) (by positivity)
  · rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
    have hs := slope ht h (one_div_pos.mpr hq') hhi hyx
    rw [one_div_one_div] at hs
    nlinarith

lemma choose_m (ht : 3 ≤ t) : (t.choose 2 : ℝ) = m t + t - 1 := by
  unfold m
  rw [← Nat.cast_sum, show (∑ i ∈ range (t-1), i) = (t-1).choose 2 by
    rw [sum_range_id, Nat.choose_two_right]]
  have he : t.choose 2 = (t-1).choose 2 + (t-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega), add_comm] using Nat.choose_succ_succ (t-1) 1
  rw [he, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  ring

theorem exp_lower (ht : 3 ≤ t) (h : Opt t x) : Real.exp (-1) ≤ F t x := by
  have hx := h.mem.1
  have hsum : (∑ i ∈ range (t-1), -((i:ℝ)/(1-i*x)*x)) = -1 := by
    rw [sum_neg_distrib, ← sum_mul, ← root_sum h, one_div_mul_cancel hx.ne']
  have hp : Real.exp (-1) ≤ ∏ i ∈ range (t-1), (1-(i:ℝ)*x) := by
    rw [← hsum, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
    have ha := factor ht h.mem hi
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le)
    exact le_of_eq (by field_simp; ring)
  have hc : 1 ≤ (t.choose 2 : ℝ)*x := by
    rw [choose_m ht, ← div_le_iff₀ hx]
    linarith [(location ht h).2]
  exact hp.trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hp) hc)

theorem exp_upper (ht : 8 ≤ t) (h : Opt t x) :
    F t x ≤ (1+4/(t:ℝ))*Real.exp (-1) := by
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hx := h.mem.1
  have hc : (t.choose 2 : ℝ) ≤ (1+4/(t:ℝ))*m t := by
    rw [choose_m (by omega), add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
      le_div_iff₀ hp]
    nlinarith [m_formula (show 3 ≤ t by omega)]
  have hprod : ∏ i ∈ range (t-1), (1-(i:ℝ)*x) ≤ Real.exp (-(m t*x)) := by
    unfold m
    rw [sum_mul, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i hi => (factor (by omega) h.mem hi).le) fun i hi => ?_
    linarith [Real.add_one_le_exp (-((i:ℝ)*x))]
  have he : m t*x*Real.exp (-(m t*x)) ≤ Real.exp (-1) := by
    rw [Real.exp_neg (m t*x), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    linarith [Real.add_one_le_exp (-1 + m t*x)]
  unfold F
  calc
    _ ≤ (t.choose 2 : ℝ)*x*Real.exp (-(m t*x)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ ((1+4/(t:ℝ))*m t)*x*Real.exp (-(m t*x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx.le) (Real.exp_pos _).le
    _ = (1+4/(t:ℝ))*(m t*x*Real.exp (-(m t*x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)


open Filter Topology
variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → ℝ}

lemma inv_n (hn : Tendsto n l atTop) : Tendsto (fun i => (n i : ℝ)⁻¹) l (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop

lemma m_limit (hn : Tendsto n l atTop) :
    Tendsto (fun i => m (n i) / (n i : ℝ)^2) l (𝓝 (1/2)) := by
  have h := inv_n hn
  have h' := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub h).mul
    ((h.const_mul 2).const_sub 1)).div_const 2
  norm_num at h'
  apply h'.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 3)] with i hi
  have hni : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  field_simp
  nlinarith [m_formula hi]

theorem opt_limit (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, Opt (n i) (p i)) :
    Tendsto (fun i => (n i : ℝ)^2 * p i) l (𝓝 2) := by
  have hu := (m_limit hn).add (inv_n hn)
  rw [add_zero] at hu
  have ha : Tendsto (fun i => ((n i : ℝ)^2 * p i)⁻¹) l (𝓝 (1/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (m_limit hn) hu ?_ ?_
    · filter_upwards [hn.eventually (eventually_ge_atTop 3),h] with i hi ho
      rw [mul_inv, mul_comm, ← one_div (p i), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (location hi ho).1 (by positivity)
    · filter_upwards [hn.eventually (eventually_ge_atTop 3),h] with i hi ho
      have hn' : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
      rw [show ((n i:ℝ)^2 * p i)⁻¹ = (1/p i)/(n i:ℝ)^2 by simp [div_eq_mul_inv,mul_comm],
        show (n i:ℝ)⁻¹ = (n i:ℝ)/(n i:ℝ)^2 by field_simp, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(location hi ho).2]) (by positivity)
  simpa using ha.inv₀ (by norm_num)

theorem opt_F_limit (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, Opt (n i) (p i)) :
    Tendsto (fun i => F (n i) (p i)) l (𝓝 (Real.exp (-1))) := by
  have hu := (((inv_n hn).const_mul 4).const_add 1).mul_const (Real.exp (-1))
  norm_num at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 3),h] with i hi ho using exp_lower hi ho
  · filter_upwards [hn.eventually (eventually_ge_atTop 8),h] with i hi ho
    simpa only [div_eq_mul_inv] using exp_upper hi ho

lemma sandwich {k : ℕ} (hx : 0 ≤ x) (hk : (k:ℝ)*x < 1) :
    Real.exp (-((k.choose 2:ℝ)*x/(1-k*x))) ≤ ∏ i ∈ range k, (1-(i:ℝ)*x) ∧
    ∏ i ∈ range k, (1-(i:ℝ)*x) ≤ Real.exp (-((k.choose 2:ℝ)*x)) := by
  have he : (k.choose 2:ℝ) = ∑ i ∈ range k, (i:ℝ) := by
    rw [← Nat.cast_sum, sum_range_id, Nat.choose_two_right]
  have hl (i : ℕ) (hi : i ∈ range k) : 1-k*x ≤ 1-i*x := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hx) _
  have hd := sub_pos.mpr hk
  rw [he, sum_mul, sum_div, ← sum_neg_distrib, Real.exp_sum, ← sum_neg_distrib, Real.exp_sum]
  constructor
  · refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
    have ha := hd.trans_le (hl i hi)
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le)
    have hb := div_le_div_of_nonneg_left (show 0 ≤ (i:ℝ)*x by positivity) hd (hl i hi)
    calc
      1 = (1-i*x)*(i*x/(1-i*x)+1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha.le
  · refine prod_le_prod₀ (fun i hi => (hd.trans_le (hl i hi)).le) fun i hi => ?_
    linarith [Real.add_one_le_exp (-((i:ℝ)*x))]

lemma linear_limit (hn : Tendsto n l atTop) (hp : Tendsto (fun i => (n i : ℝ)^2 * p i) l (𝓝 2)) :
    Tendsto (fun i => (n i : ℝ)*p i) l (𝓝 0) := by
  have h := hp.mul (inv_n hn)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have hn' : (0:ℝ) < n i := by exact_mod_cast hi
  field_simp

lemma choose_limit (hn : Tendsto n l atTop) (hp : Tendsto (fun i => (n i : ℝ)^2 * p i) l (𝓝 2)) :
    Tendsto (fun i => ((n i).choose 2:ℝ)*p i) l (𝓝 1) := by
  have h := (hp.sub (linear_limit hn hp)).div_const 2
  norm_num at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 3)] with i hi
  rw [choose_m hi]
  linear_combination -p i / 2 * m_formula hi

theorem G_limit (hn : Tendsto n l atTop) (hp : Tendsto (fun i => (n i : ℝ)^2 * p i) l (𝓝 2)) :
    Tendsto (fun i => G (n i) (p i)) l (𝓝 (Real.exp (-1))) := by
  have hc := choose_limit hn hp
  have hl := linear_limit hn hp
  have hb := Real.continuous_exp.continuousAt.tendsto.comp (hc.div (hl.const_sub 1) (by norm_num)).neg
  rw [sub_zero,div_one] at hb
  have hs : ∀ᶠ i in l, 0 ≤ p i := by
    filter_upwards [hp.eventually_const_lt (by norm_num : (0:ℝ) < 2)] with i hi
    exact (pos_of_mul_pos_right hi (by positivity)).le
  have ha := hl.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb (Real.continuous_exp.continuousAt.tendsto.comp hc.neg) ?_ ?_
  · filter_upwards [hs,ha] with i hsi hai using (sandwich hsi hai).1
  · filter_upwards [hs,ha] with i hsi hai using (sandwich hsi hai).2

theorem F_limit (hn : Tendsto n l atTop) (hp : Tendsto (fun i => (n i : ℝ)^2 * p i) l (𝓝 2)) :
    Tendsto (fun i => F (n i) (p i)) l (𝓝 (Real.exp (-1))) := by
  have hl := linear_limit hn hp
  have hz := hl.mul (inv_n hn)
  rw [mul_zero] at hz
  have hd : Tendsto (fun i => ((n i - 1 : ℕ):ℝ) * p i) l (𝓝 0) := by
    have h := hl.sub hz
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have hn' : (0:ℝ) < n i := by exact_mod_cast hi
    rw [Nat.cast_sub hi,Nat.cast_one]
    field_simp
  have h := ((choose_limit hn hp).mul (G_limit hn hp)).div (hd.const_sub 1) (by norm_num)
  rw [one_mul, sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hd.eventually_lt_const (by norm_num : (0:ℝ) < 1)]
    with i hi hi'
  have he : G (n i) (p i) = G (n i-1) (p i) * (1-((n i - 1 : ℕ):ℝ)*p i) := by
    unfold G
    rw [← prod_range_succ, Nat.sub_add_cancel hi]
  rw [Pi.div_apply]
  rw [he]
  unfold F G
  have ha := sub_pos.mpr hi'
  rw [div_eq_iff ha.ne']
  ring

def c (t : ℕ) : ℝ := 2 * (m t / (t:ℝ)^2)

lemma c_pos (ht : 3 ≤ t) : 0 < c t := by
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  have hm : 0 < m t := by nlinarith [m_formula ht]
  have ht0 : (0:ℝ) < t := by linarith
  unfold c
  positivity

lemma c_limit : Tendsto c atTop (𝓝 1) := by
  unfold c
  simpa using (m_limit (n := id) tendsto_id).const_mul 2

lemma class_bound {q : ℕ} (hq : 0 < q) :
    G (t-1) (1/(q:ℝ)) ≤ Real.exp (-(m t * (1/(q:ℝ)))) ∧
    G t (1/(q:ℝ)) ≤ G (t-1) (1/(q:ℝ)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  by_cases h : q < t-1
  · have hz (r : ℕ) (hr : q < r) : G r (1/(q:ℝ)) = 0 := by
      unfold G
      apply prod_eq_zero (Finset.mem_range.mpr hr)
      field_simp
      ring
    rw [hz _ h, hz t (by omega)]
    exact ⟨(Real.exp_pos _).le, le_rfl⟩
  have hnn (i : ℕ) (hi : i ∈ range (t-1)) : 0 ≤ 1 - (i:ℝ)*(1/q) := by
    rw [Finset.mem_range] at hi
    have he : (i:ℝ) ≤ q := by exact_mod_cast (show i ≤ q by omega)
    rw [mul_one_div, sub_nonneg, div_le_iff₀ hq', one_mul]
    exact he
  constructor
  · unfold m G
    rw [sum_mul, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ hnn fun i _ => ?_
    linarith [Real.add_one_le_exp (-((i:ℝ)*(1/q)))]
  · cases t with
    | zero => exact le_rfl
    | succ t =>
      simp only [Nat.succ_sub_one, G, prod_range_succ]
      exact mul_le_of_le_one_right (prod_nonneg hnn) (sub_le_self _ (by positivity))

theorem tilt {q : ℕ} {μ : ℝ} (ht : 3 ≤ t) (hq : 0 < q) (hμ : 0 ≤ μ) :
    F t (1/(q:ℝ)) + μ * G t (1/(q:ℝ)) ≤ Real.exp (c t * μ - 1) / c t := by
  let u := (t:ℝ)^2 / 2 * (1/q)
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hu : c t * u = m t * (1/q) := by unfold c u; field_simp
  have hc : (t.choose 2 : ℝ) * (1/q) ≤ u := by
    unfold u
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [choose_m ht]
    nlinarith [m_formula ht]
  obtain ⟨h₁,h₂⟩ := class_bound (t := t) hq
  rw [← hu] at h₁
  change (t.choose 2 : ℝ) * (1/q) * G (t-1) (1/(q:ℝ)) + _ ≤ _
  calc
    _ ≤ u * Real.exp (-(c t*u)) + μ * Real.exp (-(c t*u)) := by
      exact add_le_add ((mul_le_mul_of_nonneg_left h₁ (by positivity :
        0 ≤ (t.choose 2 : ℝ)*(1/q))).trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
        (mul_le_mul_of_nonneg_left (h₂.trans h₁) hμ)
    _ ≤ _ := by
      rw [← add_mul, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (c_pos ht), ← Real.exp_add]
      linarith [Real.add_one_le_exp (c t * μ - 1 + c t*u)]

theorem tilt_eventually {ε : ℝ} (he : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ᶠ t in atTop,
      Real.exp (c t * μ - 1) / c t ≤ Real.exp (-1) + μ*(Real.exp (-1)+ε) := by
  let a := Real.exp (-1)
  have ha : 0 < a := Real.exp_pos _
  let μ := ε/(2*(a+ε))
  have hm : 0 < μ := by unfold μ; positivity
  have hm' : μ < 1 := by unfold μ; rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨μ, hm, hm', ?_⟩
  have hh : μ*(a+ε) = ε/2 := by unfold μ; field_simp
  have hs : Real.exp (μ - 1) < a + μ*(a+ε) := by
    rw [show μ-1 = -1 - -μ by ring, Real.exp_sub, div_lt_iff₀ (Real.exp_pos _)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    change a < _
    nlinarith [congrArg (fun r : ℝ => μ*r) hh]
  have hl := (Real.continuous_exp.continuousAt.tendsto.comp
    ((c_limit.mul_const μ).sub_const 1)).div c_limit (by norm_num)
  rw [one_mul, div_one] at hl
  exact (hl.eventually_lt_const hs).mono (fun _ h => h.le)

end Inducibility.Scalar
