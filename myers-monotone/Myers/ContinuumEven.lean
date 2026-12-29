module

public import Myers.ContinuumUpper
public import Myers.ContinuumProps
public import Myers.DenseShort

@[expose] public section

/-! In even parity, monotonicity of A in its first argument lets us
move the test point to the continuum boundary. This avoids estimating
a triangle and saves the second error term of the continuum comparison. -/
namespace Myers.K7.Limit
open Filter Topology

private theorem closed_upper {x c : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ q : ℚ, 0 ≤ q → (q:ℝ) ≤ x → f q ≤ c) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ x) :
    f z ≤ c := by
  rcases hz.eq_or_lt with rfl|hz
  · simpa using h 0 le_rfl (by simpa using hz')
  by_contra! hc
  have he : ∀ᶠ w in 𝓝 z, c < f w := hf.continuousAt.eventually (lt_mem_nhds hc)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show max 0 (z-a) < z by exact max_lt hz (by linarith))
  have hq0 := (le_max_left _ _).trans hq.le
  refine (h q (by exact_mod_cast hq0) (hq'.le.trans hz')).not_gt (ha' ?_)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_max_right _ _).trans_lt hq]

variable (s h : ℕ) (hs : 2 ≤ s) {x y : ℚ}
include hs

theorem even_at (_hx : 0 ≤ x) (hy : 0 ≤ y) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ x / (X false s h:ℝ)) :
    U0 false s z - z*(y / (X false s h:ℝ)) - delta1 false s (N false s h) ≤
      (A false s h x y:ℝ) / ((X false s h:ℝ)*Y false s h) := by
  let L := (X false s h:ℝ)
  have hL : 0 < L := by unfold L;rw [castX];exact scale_pos (norm_pos _ _ _) _
  let g := fun v : ℝ => U0 false s (v/L) - v/L*(y/L) - delta1 false s (N false s h)
  have hg : Continuous g :=
    (((continuous_area s s).comp (continuous_id'.div_const L)).sub
      ((continuous_id'.div_const L).mul continuous_const)).sub continuous_const
  have hq (q : ℚ) (hq : 0 ≤ q) (hq' : (q:ℝ) ≤ x) :
      g q ≤ (A false s h x y:ℝ)/(L*L) := by
    have hA := A_mono false s h y (show q ≤ x by exact_mod_cast hq')
    have hZ := Z_even_bound s h hq hy
    have h' : U false s h q - q*y ≤ A false s h x y :=
      le_trans (sub_le_sub_left hZ _) hA
    have hr := div_le_div_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr h')
      (mul_nonneg hL.le hL.le)
    rw [Rat.cast_sub,Rat.cast_mul,sub_div,← div_mul_div_comm] at hr
    have hu : U0 false s (q/L)-delta1 false s (N false s h) ≤ (U false s h q:ℝ)/(L*L) :=
      (U_sharp false s h hs hq).1
    unfold g
    linarith only [hu,hr]
  have he := closed_upper hg hq (mul_nonneg hz hL.le) ((le_div_iff₀ hL).mp hz')
  unfold g at he
  rw [mul_div_cancel_right₀ _ hL.ne'] at he
  exact he

theorem even_rep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z, 0 ≤ z ∧ z ≤ a ∧ A0 false s a b = U0 false s z - z*b := by
  have hh : 0 < s := by omega
  by_cases h : rt s a + rt s b ≤ 2
  · exact ⟨a,ha,le_rfl,by rw [A0,ite_eq_left h];rfl⟩
  rw [A0,ite_eq_right h]
  rcases le_total (rt s b) 2 with hr|hr
  · let z := (2-rt s b)^s
    have hz : 0 ≤ z := pow_nonneg (by linarith) _
    have e : rt s z = 2-rt s b := pow_rt hh (by linarith)
    have hz' : z ≤ a := by
      have := pow_le_pow_left₀ (rt_nonneg s hz) (show rt s z ≤ rt s a by linarith) s
      rwa [rt_pow hh hz,rt_pow hh ha] at this
    refine ⟨z,hz,hz',?_⟩
    change total s s - area s s b = area s s z - z*b
    linarith only [area_cross hh hh hz hb (by linarith)]
  · refine ⟨0,le_rfl,ha,?_⟩
    change total s s - area s s b = area s s 0 - 0*b
    rw [area_top hr,area_zero hh]
    ring

theorem even_sharp (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A0 false s (x / (X false s h:ℝ)) (y / (X false s h:ℝ)) - delta1 false s (N false s h) ≤
      (A false s h x y:ℝ) / ((X false s h:ℝ)*Y false s h) := by
  have hX : (0:ℝ) < X false s h := by rw [castX];exact scale_pos (norm_pos _ _ _) _
  obtain ⟨z,hz,hz',he⟩ := even_rep s hs (show 0 ≤ x / (X false s h:ℝ) by positivity)
    (show 0 ≤ y / (X false s h:ℝ) by positivity)
  rw [he]
  exact even_at s h hs hx hy hz hz'

end Myers.K7.Limit
