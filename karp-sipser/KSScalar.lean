module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Scalar recursion for the two exposure fractions of a bipartite graph.
The critical parameter is excluded only in the strict stability argument. -/
namespace KSScalar
noncomputable section
open Filter Topology Set
variable {c x y : ℝ}

def g (c x : ℝ) : ℝ := Real.exp (-c * x)

def seq (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => g c (g c (seq c n))

def alpha (c : ℝ) : ℝ := ⨆ n, seq c n
def beta (c : ℝ) : ℝ := g c (alpha c)

theorem g_pos (c x : ℝ) : 0 < g c x := Real.exp_pos _
theorem g_le_one (hc : 0 < c) (hx : 0 ≤ x) : g c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hx)

@[fun_prop] theorem g_cont (c : ℝ) : Continuous (g c) := by unfold g; fun_prop

theorem g_anti (hc : 0 < c) : StrictAnti (g c) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hc))

theorem seq_nonneg (c : ℝ) (n : ℕ) : 0 ≤ seq c n := by
  cases n with
  | zero => exact le_rfl
  | succ => exact (g_pos _ _).le

theorem seq_mono (hc : 0 < c) : Monotone (seq c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact seq_nonneg c 1
  | succ n ih => exact (g_anti hc).antitone ((g_anti hc).antitone ih)

theorem seq_le_one (hc : 0 < c) (n : ℕ) : seq c n ≤ 1 := by
  cases n with
  | zero => simp [seq]
  | succ => exact g_le_one hc (g_pos _ _).le

theorem tendsto_seq (hc : 0 < c) : Tendsto (seq c) atTop (𝓝 (alpha c)) :=
  tendsto_atTop_ciSup (seq_mono hc) ⟨1, by
    rintro _ ⟨n,rfl⟩
    exact seq_le_one hc n⟩

theorem g_beta (hc : 0 < c) : g c (beta c) = alpha c := by
  have h := (g_cont c).continuousAt.tendsto.comp
    ((g_cont c).continuousAt.tendsto.comp (tendsto_seq hc))
  have h' := (tendsto_seq hc).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h h'

theorem alpha_pos (hc : 0 < c) : 0 < alpha c := by
  rw [← g_beta hc]; exact g_pos _ _

theorem beta_pos (c : ℝ) : 0 < beta c := g_pos _ _
theorem beta_le_one (hc : 0 < c) : beta c ≤ 1 := g_le_one hc (alpha_pos hc).le

theorem alpha_min (hc : 0 < c) (hx : g c (g c x) ≤ x) : alpha c ≤ x := by
  apply le_of_tendsto (tendsto_seq hc)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact (g_pos _ _).le.trans hx
  | succ n ih => exact ((g_anti hc).antitone ((g_anti hc).antitone ih)).trans hx

theorem alpha_le_beta (hc : 0 < c) : alpha c ≤ beta c :=
  alpha_min hc (by rw [g_beta hc]; exact le_rfl)

theorem root_bounds (hc : 0 < c) (hx : g c (g c x) = x) :
    alpha c ≤ x ∧ x ≤ beta c := by
  refine ⟨alpha_min hc hx.le,?_⟩
  have h : alpha c ≤ g c x := alpha_min hc (by rw [hx])
  exact hx.ge.trans ((g_anti hc).antitone h)

private def gap (c x : ℝ) : ℝ := g c (g c x) - x
private def gap' (c x : ℝ) : ℝ := c^2 * g c x * g c (g c x) - 1
private def gap'' (c x : ℝ) : ℝ :=
  c^3 * g c x * g c (g c x) * (c * g c x - 1)

def potential (c x : ℝ) : ℝ := g c (g c x) + (1+c*x)*g c x - 1

private theorem dg (c x : ℝ) : HasDerivAt (g c) (-c * g c x) x := by
  unfold g; simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-c)).exp

private theorem dgg (c x : ℝ) :
    HasDerivAt (fun u => g c (g c u)) (c^2 * g c x * g c (g c x)) x := by
  convert (dg c (g c x)).comp x (dg c x) using 1
  · rfl
  ring

private theorem dgap (c x : ℝ) : HasDerivAt (gap c) (gap' c x) x :=
  (dgg c x).sub (hasDerivAt_id' x)

private theorem dgap' (c x : ℝ) : HasDerivAt (gap' c) (gap'' c x) x := by
  unfold gap' gap''
  convert ((((dg c x).const_mul (c^2)).mul (dgg c x)).sub_const 1) using 1
  ring

private theorem dpotential (c x : ℝ) :
    HasDerivAt (potential c) (c^2 * g c x * gap c x) x := by
  unfold potential gap
  have h := (((hasDerivAt_id' x).const_mul c).const_add 1).mul (dg c x)
  convert ((dgg c x).add h).sub_const 1 using 1
  ring

private theorem gap_cont (c : ℝ) : Continuous (gap c) :=
  continuous_iff_continuousAt.mpr fun x => (dgap c x).continuousAt

private theorem gap'_cont (c : ℝ) : Continuous (gap' c) :=
  continuous_iff_continuousAt.mpr fun x => (dgap' c x).continuousAt

private theorem between_roots {a b : ℝ} (hab : a < b)
    (ha : gap c a = 0) (hb : gap c b = 0) :
    ∃ x ∈ Ioo a b, gap' c x = 0 :=
  exists_hasDerivAt_eq_zero hab (gap_cont c).continuousOn
    (ha.trans hb.symm) (fun x _ => dgap c x)

private theorem between_extrema (hc : 0 < c) {a b : ℝ} (hab : a < b)
    (ha : gap' c a = 0) (hb : gap' c b = 0) :
    ∃ x ∈ Ioo a b, c * g c x = 1 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_zero hab (gap'_cont c).continuousOn
    (ha.trans hb.symm) (fun x _ => dgap' c x)
  have pos : 0 < c^3 * g c x * g c (g c x) :=
    mul_pos (mul_pos (pow_pos hc _) (g_pos _ _)) (g_pos _ _)
  exact ⟨x, hx, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos.ne')⟩

private theorem no_three (hc : 0 < c) {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (ha : gap' c a = 0) (hb : gap' c b = 0) (hd : gap' c d = 0) : False := by
  obtain ⟨x,hx,ex⟩ := between_extrema hc hab ha hb
  obtain ⟨y,hy,ey⟩ := between_extrema hc hbd hb hd
  exact (mul_lt_mul_of_pos_left (g_anti hc (hx.2.trans hy.1)) hc).ne (ey.trans ex.symm)

private theorem no_four (hc : 0 < c) {a b d e : ℝ} (hab : a < b) (hbd : b < d) (hde : d < e)
    (ha : gap c a = 0) (hb : gap c b = 0) (hd : gap c d = 0) (he : gap c e = 0) : False := by
  obtain ⟨x,hx,ex⟩ := between_roots hab ha hb
  obtain ⟨y,hy,ey⟩ := between_roots hbd hb hd
  obtain ⟨z,hz,ez⟩ := between_roots hde hd he
  exact no_three hc (hx.2.trans hy.1) (hy.2.trans hz.1) ex ey ez

private theorem ga (hc : 0 < c) : gap c (alpha c) = 0 := sub_eq_zero.mpr (g_beta hc)
private theorem gb (hc : 0 < c) : gap c (beta c) = 0 := by
  unfold gap; rw [g_beta hc]; exact sub_self _

private theorem ga_ne (hc : 0 < c) (hne : c ≠ Real.exp 1) : gap' c (alpha c) ≠ 0 := by
  intro h
  rcases (alpha_le_beta hc).eq_or_lt with eq | lt
  · have ee : c^2 * beta c * alpha c = 1 := by
      have h0 : c^2 * beta c * g c (beta c) = 1 := sub_eq_zero.mp h
      rwa [g_beta hc] at h0
    rw [← eq] at ee
    have h1 : c*alpha c = 1 := by
      nlinarith [mul_pos hc (alpha_pos hc)]
    have ht : alpha c = Real.exp (-1) := by
      calc
        _ = g c (alpha c) := eq
        _ = _ := by unfold g; rw [neg_mul, h1]
    rw [ht,Real.exp_neg,← div_eq_mul_inv] at h1
    exact hne ((div_eq_one_iff_eq (Real.exp_pos 1).ne').mp h1)
  · have cont : Continuous (fun x => g c x - x) := (g_cont _).sub continuous_id'
    have ha : 0 < g c (alpha c) - alpha c := sub_pos.mpr lt
    have hb : g c (beta c) - beta c < 0 := by rw [g_beta hc]; exact sub_neg.mpr lt
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' lt.le cont.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨hb.le,ha.le⟩)
    change g c x - x = 0 at ex
    have ax : alpha c < x := hx.1.lt_of_ne (by rintro rfl; linarith)
    have xb : x < beta c := hx.2.lt_of_ne (by rintro rfl; linarith)
    have gx : gap c x = 0 := by unfold gap; rw [sub_eq_zero.mp ex, ex]
    obtain ⟨u,hu,eu⟩ := between_roots ax (ga hc) gx
    obtain ⟨v,hv,ev⟩ := between_roots xb gx (gb hc)
    exact no_three hc hu.1 (hu.2.trans hv.1) h eu ev

private theorem ga_neg (hc : 0 < c) (hne : c ≠ Real.exp 1) : gap' c (alpha c) < 0 := by
  apply lt_of_le_of_ne _ (ga_ne hc hne)
  by_contra! h
  have t := (dgap c (alpha c)).tendsto_slope.mono_left
    (show 𝓝[<] (alpha c) ≤ 𝓝[≠] (alpha c) from nhdsLT_le_nhdsNE _)
  obtain ⟨x,hx,hs⟩ := (eventually_mem_nhdsWithin.and (t.eventually (lt_mem_nhds h))).exists
  change x < alpha c at hx
  rw [slope_def_field,ga hc,sub_zero] at hs
  have gp : 0 < gap c x := sub_pos.mpr (lt_of_not_ge fun hl => hx.not_ge (alpha_min hc hl))
  exact hs.not_ge (div_nonpos_of_nonneg_of_nonpos gp.le (sub_nonpos.mpr hx.le))

theorem stable (hc : 0 < c) (hne : c ≠ Real.exp 1) : c^2 * alpha c * beta c < 1 := by
  have eq : g c (g c (alpha c)) = alpha c := g_beta hc
  have h := ga_neg hc hne
  unfold gap' at h
  rw [eq] at h
  unfold beta
  linarith

private theorem interior_gap (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (xb : x < beta c) (gx : gap c x = 0)
    (ay : alpha c < y) (yx : y < x) : gap c y < 0 := by
  have t := (dgap c (alpha c)).tendsto_slope.mono_left
    (show 𝓝[>] (alpha c) ≤ 𝓝[≠] (alpha c) from nhdsGT_le_nhdsNE _)
  have ev : ∀ᶠ u in 𝓝[>] (alpha c), u < y :=
    (eventually_lt_nhds ay).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,uy,hs⟩ := (eventually_mem_nhdsWithin.and
    (ev.and (t.eventually (gt_mem_nhds (ga_neg hc hne))))).exists
  change alpha c < u at hu
  rw [slope_def_field, ga hc, sub_zero] at hs
  have gu : gap c u < 0 := by
    by_contra! h
    exact hs.not_ge (div_nonneg h (sub_nonneg.mpr hu.le))
  by_contra! hy
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc uy.le (gap_cont c).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨gu.le,hy⟩)
  exact no_four hc (hu.trans_le hv.1) (hv.2.trans_lt yx) xb (ga hc) h gx (gb hc)

theorem potential_lt (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (ax : alpha c < x) (xb : x < beta c) (fx : g c (g c x) = x) :
    potential c x < potential c (alpha c) := by
  have cont : Continuous (potential c) :=
    continuous_iff_continuousAt.mpr fun z => (dpotential c z).continuousAt
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (potential c)
    (fun z => c^2 * g c z * gap c z) ax cont.continuousOn (fun z _ => dpotential c z)
  have neg := interior_gap hc hne xb (sub_eq_zero.mpr fx) hy.1 hy.2
  have h := mul_neg_of_pos_of_neg (mul_pos (pow_pos hc 2) (g_pos c y)) neg
  change c^2 * g c y * gap c y = _ at eq
  rw [eq] at h
  by_contra! hh
  exact h.not_ge (div_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ax.le))

def score (c x y : ℝ) : ℝ := x+y+c*x*y-1

theorem potential_alpha (hc : 0 < c) :
    potential c (alpha c) = score c (alpha c) (beta c) := by
  unfold potential score
  change g c (beta c) + (1+c*alpha c)*beta c - 1 = _
  rw [g_beta hc]
  ring

theorem exact_selection (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (fx : x = g c y) (fy : y = g c x)
    (h : score c (alpha c) (beta c) ≤ score c x y) :
    x = alpha c ∧ y = beta c ∨ x = beta c ∧ y = alpha c := by
  have f : g c (g c x) = x := by rw [← fy, ← fx]
  obtain ⟨lo,hi⟩ := root_bounds hc f
  rcases lo.eq_or_lt with h1 | l
  · exact .inl ⟨h1.symm, by rw [fy,← h1]; rfl⟩
  rcases hi.eq_or_lt with h2 | r
  · exact .inr ⟨h2, by rw [fy,h2,g_beta hc]⟩
  have hlt := potential_lt hc hne l r f
  rw [potential_alpha hc] at hlt
  have eq : potential c x = score c x y := by
    unfold potential score
    rw [f,← fy]
    ring
  rw [eq] at hlt
  exact False.elim (hlt.not_ge h)

private def residual (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  max |p.1 - g c p.2| (max |p.2 - g c p.1| (score c (alpha c) (beta c) - score c p.1 p.2))

private def err (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (max |p.1-alpha c| |p.2-beta c|) (max |p.1-beta c| |p.2-alpha c|)

private theorem exact_residual (hc : 0 < c) (hne : c ≠ Real.exp 1) (p : ℝ × ℝ)
    (h : residual c p ≤ 0) : err c p ≤ 0 := by
  obtain ⟨hx,hy,hs⟩ := (show |p.1 - g c p.2| ≤ 0 ∧ |p.2 - g c p.1| ≤ 0 ∧
      score c (alpha c) (beta c) - score c p.1 p.2 ≤ 0 by
    simpa only [residual,max_le_iff] using h)
  have ex := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)))
  have ey := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _)))
  unfold err
  rcases exact_selection hc hne ex ey (sub_nonpos.mp hs) with ⟨a,b⟩ | ⟨a,b⟩
  · exact min_le_of_left_le (by simp [a,b])
  · exact min_le_of_right_le (by simp [a,b])

private theorem compact_selection (hc : 0 < c) (hne : c ≠ Real.exp 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1), residual c p ≤ δ → err c p < ε := by
  let B := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p | ε ≤ err c p}
  have herr : Continuous (err c) := by unfold err; fun_prop
  have hr : Continuous (residual c) := by unfold residual score; fun_prop
  have hb : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const herr)
  by_cases h : B.Nonempty
  · obtain ⟨p,hp,minp⟩ := hb.exists_isMinOn h hr.continuousOn
    have pos : 0 < residual c p := by
      by_contra! neg
      exact he.not_ge (le_trans hp.2 (exact_residual hc hne p neg))
    refine ⟨residual c p/2, half_pos pos,?_⟩
    intro z hz hz'
    by_contra! bad
    exact (half_lt_self pos).not_ge ((show residual c p ≤ residual c z from minp
      (show z ∈ B from ⟨hz,bad⟩)).trans hz')
  · refine ⟨1,one_pos,?_⟩
    intro p hp _
    by_contra! bad
    exact h ⟨p,hp,bad⟩

/-- Approximate cavity equations and the lower unmatched-count bound
force proximity to the extremal pair, in one of its two orientations. -/
theorem selection (hc : 0 < c) (hne : c ≠ Real.exp 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |x-g c y| ≤ δ → |y-g c x| ≤ δ →
      alpha c + beta c + c*alpha c*beta c - 1 - δ ≤ x+y+c*x*y-1 →
      (|x-alpha c| < ε ∧ |y-beta c| < ε) ∨ (|x-beta c| < ε ∧ |y-alpha c| < ε) := by
  obtain ⟨δ,hd,sel⟩ := compact_selection hc hne he
  refine ⟨δ,hd,?_⟩
  intro x hx y hy ex ey h
  have hs : score c (alpha c) (beta c) - score c x y ≤ δ := by unfold score; linarith
  have h' := sel (x,y) ⟨hx,hy⟩ (max_le ex (max_le ey hs))
  simpa only [err,min_lt_iff,max_lt_iff] using h'

/-- The finite-depth message deficiency converges to the extremal score. -/
theorem tendsto_lower (hc : 0 < c) :
    Tendsto (fun n => seq c (n+1) - (1 - (1+c*seq c (n+1))*g c (seq c (n+1))))
      atTop (𝓝 (score c (alpha c) (beta c))) := by
  have h : Continuous (fun x => x - (1 - (1+c*x)*g c x)) := by fun_prop
  have eq : score c (alpha c) (beta c) =
      alpha c - (1 - (1+c*alpha c)*g c (alpha c)) := by unfold score beta; ring
  rw [eq]
  exact (h.tendsto (alpha c)).comp ((tendsto_seq hc).comp (tendsto_add_atTop_nat 1))

#print axioms stable
#print axioms selection
#print axioms tendsto_lower
end
end KSScalar
