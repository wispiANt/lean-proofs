module

/- Square roots of maximal accretive operators and the reduction to a dyadic square function.
informal-proof.md sections 2 and 3. `IsSqrtOp` is defined in `Kato.Sqrt.Cayley`. -/
public import Kato.Sqrt.Quadratic

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal Topology

noncomputable section

namespace Kato

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Section 2: an injective maximal accretive operator has exactly one maximal accretive root. -/
theorem existsUnique_isSqrtOp {L : H →ₗ.[ℂ] H} (hL : L.IsMaximalAccretive)
    (hinj : ∀ x : L.domain, L x = 0 → (x : H) = 0) : ∃! R, IsSqrtOp R L :=
  existsUnique_isSqrtOp' hL hinj

namespace FormSys

variable (S : FormSys V H K) {lam Lam : ℝ} (a : Coeff K lam Lam)

/-- `R_t f` solves `w + t² L w = f`. -/
theorem res_solve {t : ℝ} (ht : 0 < t) (f : H) : ∃ l, (S.res a t f, l) ∈ (S.op a).graph ∧
    S.res a t f + ((t ^ 2 : ℝ) : ℂ) • l = f := by
  refine ⟨_, S.res_mem_graph a ht f, ?_⟩
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [smul_smul, Complex.ofReal_pow, mul_inv_cancel₀ (pow_ne_zero 2 this), one_smul]
  abel

theorem res_eq {t : ℝ} (ht : 0 < t) {w l f : H} (h : (w, l) ∈ (S.op a).graph)
    (hf : w + ((t ^ 2 : ℝ) : ℂ) • l = f) : S.res a t f = w := by
  obtain ⟨m, hm, hm'⟩ := S.res_solve a ht f
  exact solve_unique (S.isMaximalAccretive_op a) hm h (sq_nonneg t) (hm'.trans hf.symm)

theorem op_inj (hD : ∀ u, S.D u = 0 → u = 0) (x : (S.op a).domain) (hx : S.op a x = 0) :
    (x : H) = 0 := by
  have h := (S.op a).mem_graph x
  rw [hx, S.mem_graph_op_iff] at h
  obtain ⟨u, hu, h⟩ := h
  have h1 := a.low (S.D u)
  rw [h u, inner_zero_left, Complex.zero_re] at h1
  have h2 : ‖S.D u‖ = 0 := by
    by_contra h3
    have : 0 < ‖S.D u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h3)
    nlinarith [mul_pos a.pos (pow_pos this 2)]
  rw [← hu, hD u (norm_eq_zero.1 h2), map_zero]

theorem op_pairing (x y x' y' : H) (h : (x, y) ∈ (S.op a).graph)
    (h' : (x', y') ∈ (S.op a.adj).graph) : ⟪y, x'⟫_ℂ = ⟪x, y'⟫_ℂ := by
  obtain ⟨u, rfl, hu⟩ := (S.mem_graph_op_iff a).1 h
  obtain ⟨u', rfl, hu'⟩ := (S.mem_graph_op_iff a.adj).1 h'
  rw [← hu u', ← inner_conj_symm (S.j u), ← hu' u, inner_conj_symm]
  exact (ContinuousLinearMap.adjoint_inner_right a.M _ _).symm

theorem res_tendsto (f : H) :
    Filter.Tendsto (fun n : ℕ => S.res a (2 ^ (-(n : ℤ))) f) Filter.atTop (𝓝 f) := by
  have ht : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv⟩ := S.dense.exists_dist_lt f (by positivity : 0 < ε / 4)
  rw [dist_eq_norm] at hv
  have h1 := (ht.const_mul (Lam / Real.sqrt lam)).mul_const ‖S.D v‖
  rw [mul_zero, zero_mul] at h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually_lt_const (by positivity : 0 < ε / 4))
  refine ⟨N, fun n hn => ?_⟩
  have hp : (0 : ℝ) < 2 ^ (-(n : ℤ)) := by positivity
  have h2 := (S.norm_res_sub_le a hp v).1.trans_lt (hN n hn)
  have h3 := (S.norm_res_le a hp (f - S.j v)).trans_lt hv
  rw [dist_eq_norm]
  calc _ = ‖S.res a (2 ^ (-(n : ℤ))) (f - S.j v) + (S.res a (2 ^ (-(n : ℤ))) (S.j v) - S.j v)
        - (f - S.j v)‖ := by congr 1; rw [map_sub]; abel
    _ ≤ ‖S.res a (2 ^ (-(n : ℤ))) (f - S.j v)‖ +
        ‖S.res a (2 ^ (-(n : ℤ))) (S.j v) - S.j v‖ + ‖f - S.j v‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

theorem sum_theta_le {C : ℝ≥0} {F : K}
    (h : ∑' k : ℤ, ‖S.theta a (2 ^ k) F‖ₑ ^ 2 ≤ C * ‖F‖ₑ ^ 2) (n N : ℕ) :
    ∑ m ∈ Finset.range N, ‖S.theta a (2 ^ (((m + 1 : ℕ) : ℤ) - n)) F‖ ^ 2 ≤ C * ‖F‖ ^ 2 := by
  have h1 := tsum_comp_le_tsum_of_injective
    (f := fun m : ℕ => (((m + 1 : ℕ) : ℤ) - n)) (fun x y hxy => by simpa using hxy)
    (fun k : ℤ => ‖S.theta a (2 ^ k) F‖ₑ ^ 2)
  have h2 := ((sum_le_tsum (Finset.range N)).trans h1).trans h
  simp only [eNorm_eq_nnNorm] at h2
  have h3 : ∑ m ∈ Finset.range N, ‖S.theta a (2 ^ (((m + 1 : ℕ) : ℤ) - n)) F‖₊ ^ 2 ≤
      C * ‖F‖₊ ^ 2 := by exact_mod_cast h2
  have h4 := NNReal.coe_le_coe.2 h3
  simpa only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_mul, coe_nnNorm] using h4

/-- Section 3, upper bound on `D(L)`. -/
theorem upper_core {C : ℝ≥0} (hD : ∀ u, S.D u = 0 → u = 0)
    (h : ∀ x : V, ∑' k : ℤ, ‖S.theta a (2 ^ k) (S.D x)‖ₑ ^ 2 ≤ C * ‖S.D x‖ₑ ^ 2)
    {R R' : H →ₗ.[ℂ] H} (hR : IsSqrtOp R (S.op a)) (hR' : IsSqrtOp R' (S.op a.adj))
    {u : V} {r y : H} (hr : (S.j u, r) ∈ R.graph) (hy : (r, y) ∈ R.graph) :
    ‖r‖ ≤ 3 / 2 * Real.sqrt (75 * C) * ‖S.D u‖ := by
  have hL := S.isMaximalAccretive_op a
  have hL' := S.isMaximalAccretive_op a.adj
  have hly : (S.j u, y) ∈ (S.op a).graph := (hR.2 _ _).2 ⟨_, hr, hy⟩
  have hpos : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  choose τ hτ hτg using fun k : ℤ => S.res_solve a.adj (hpos k) r
  choose s hs hsτ using fun k : ℤ => (hR'.2 _ _).1 (hτ k)
  -- one telescoping term
  have hstep : ∀ k : ℤ, ‖⟪S.res a (2 ^ k) r - S.res a (2 ^ (k + 1)) r, r⟫_ℂ‖ ≤
      3 / 2 * (‖S.theta a (2 ^ (k + 1)) (S.D u)‖ * ((2 : ℝ) ^ k * ‖s k‖)) := fun k => by
    have e2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hsk := hs k
    have ht0 := hpos k
    rw [e2]
    generalize (2 : ℝ) ^ k = t at *
    have h2t : 0 < 2 * t := by positivity
    obtain ⟨l, hl, hlr⟩ := S.res_solve a h2t r
    obtain ⟨m, hm, hmy⟩ := S.res_solve a h2t y
    have hql := (hR.comm hL h2t hy hl hlr hm hmy).2
    have e3 : S.res a t (S.res a (2 * t) r + ((t ^ 2 : ℝ) : ℂ) • l) = S.res a (2 * t) r :=
      S.res_eq a ht0 hl rfl
    generalize S.res a (2 * t) r = q at *
    have e4 : S.res a t r - q = ((3 * t ^ 2 : ℝ) : ℂ) • S.res a t l := by
      rw [← hlr]
      nth_rw 2 [← e3]
      rw [← map_sub, ← map_smul]
      congr 1; push_cast; module
    have e5 : S.theta a (2 * t) (S.D u) = ((2 * t : ℝ) : ℂ) • S.res a (2 * t) y :=
      S.theta_D_of_mem_graph a h2t hly
    have e6 : ⟪S.res a t l, r⟫_ℂ = ⟪S.res a (2 * t) y, s k⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, S.adjoint_res a ht0]
      exact hR.pairing hL hL' (S.op_inj a.adj hD) (S.op_pairing a) hR' hql hsk
    rw [e4, inner_smul_left, e6, e5, norm_mul, norm_smul, Complex.conj_ofReal, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h2t.le, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 3 * t ^ 2 * (‖S.res a (2 * t) y‖ * ‖s k‖) := by gcongr; exact norm_inner_le_norm _ _
      _ = _ := by ring
  -- finite sums
  have hsum : ∀ n : ℕ, ‖⟪S.res a (2 ^ (-(n : ℤ))) r - S.res a (2 ^ (n : ℤ)) r, r⟫_ℂ‖ ≤
      3 / 2 * Real.sqrt (75 * C) * ‖S.D u‖ * ‖r‖ := fun n => by
    have e := Finset.sum_range_sub'
      (fun m : ℕ => ⟪S.res a (2 ^ ((m : ℤ) - n)) r, r⟫_ℂ) (2 * n)
    have e1 : (((2 * n : ℕ) : ℤ) - n) = n := by push_cast; ring
    rw [e1, Nat.cast_zero, zero_sub, ← inner_sub_left] at e
    rw [← e]
    have h1 : ∀ m ∈ Finset.range (2 * n),
        ‖⟪S.res a (2 ^ ((m : ℤ) - n)) r, r⟫_ℂ - ⟪S.res a (2 ^ (((m + 1 : ℕ) : ℤ) - n)) r, r⟫_ℂ‖ ≤
        3 / 2 * (‖S.theta a (2 ^ (((m + 1 : ℕ) : ℤ) - n)) (S.D u)‖ *
          ((2 : ℝ) ^ ((m : ℤ) - n) * ‖s (m - n)‖)) := fun m _ => by
      have := hstep ((m : ℤ) - n)
      rwa [show (m : ℤ) - n + 1 = ((m + 1 : ℕ) : ℤ) - n by push_cast; ring, inner_sub_left] at this
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum h1)).trans ?_
    rw [← Finset.mul_sum]
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (2 * n))
      (fun m : ℕ => ‖S.theta a (2 ^ (((m + 1 : ℕ) : ℤ) - n)) (S.D u)‖)
      (fun m : ℕ => (2 : ℝ) ^ ((m : ℤ) - n) * ‖s (m - n)‖)
    have h3 := Real.sqrt_le_sqrt (S.sum_theta_le a (h u) n (2 * n))
    have h4 := Real.sqrt_le_sqrt (quad hR' hL' r hs hsτ hτg n (2 * n))
    calc _ ≤ 3 / 2 * (Real.sqrt (C * ‖S.D u‖ ^ 2) * Real.sqrt (75 * ‖r‖ ^ 2)) := by
          gcongr
          exact h2.trans (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by
          rw [Real.sqrt_mul (NNReal.coe_nonneg C), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 75),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 75), Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
          ring
  -- the limits
  have hinf : Filter.Tendsto (fun n : ℕ => S.res a (2 ^ (n : ℤ)) r) Filter.atTop (𝓝 0) := by
    have hb : ∀ n : ℕ, ‖S.res a (2 ^ (n : ℤ)) r‖ ≤ 4 * ‖S.j u‖ * (2⁻¹ : ℝ) ^ n := fun n => by
      have ht := hpos n
      obtain ⟨l, hl, hl'⟩ := S.res_solve a ht (S.j u)
      obtain ⟨m, hm, hm'⟩ := S.res_solve a ht r
      obtain ⟨h1, h2⟩ := hR.comm hL ht hr hl hl' hm hm'
      have h3 := sq_bound hR.1 ht h1 h2
      have h4 := S.norm_res_le a ht (S.j u)
      rw [eq_sub_iff_add_eq'.2 hl'] at h3
      have h5 := norm_sub_le (S.j u) (S.res a (2 ^ (n : ℤ)) (S.j u))
      rw [inv_pow, ← zpow_natCast (2 : ℝ) n, ← div_eq_mul_inv, le_div_iff₀ ht]
      linarith
    refine squeeze_zero_norm hb ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul (4 * ‖S.j u‖)
  have hlim := (((S.res_tendsto a r).sub hinf).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := r))).norm
  have hle := le_of_tendsto' hlim hsum
  rw [sub_zero, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hle
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact hle) h0

/-- Section 3, upper bound on `V`. -/
theorem upper {C : ℝ≥0} (hD : ∀ u, S.D u = 0 → u = 0)
    (h : ∀ x : V, ∑' k : ℤ, ‖S.theta a (2 ^ k) (S.D x)‖ₑ ^ 2 ≤ C * ‖S.D x‖ₑ ^ 2)
    {R R' : H →ₗ.[ℂ] H} (hR : IsSqrtOp R (S.op a)) (hR' : IsSqrtOp R' (S.op a.adj)) (u : V) :
    ∃ r, (S.j u, r) ∈ R.graph ∧ ‖r‖ ≤ 3 / 2 * Real.sqrt (75 * C) * ‖S.D u‖ := by
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.1 (S.dense_dom a u)
  have h1 : ∀ n, ∃ r y, (S.j (v n), r) ∈ R.graph ∧ (r, y) ∈ R.graph := fun n => by
    obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.1 (show S.j (v n) ∈ (S.op a).domain from hv n)
    obtain ⟨r, hr⟩ := (hR.2 _ _).1 hy
    exact ⟨r, y, hr⟩
  choose r y hr hy using h1
  have hjv := (S.j.continuous.tendsto u).comp hvu
  have hDv := (S.D.continuous.tendsto u).comp hvu
  have hc : CauchySeq r := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 := (cauchySeq_iff_tendsto_dist_atTop_0.1 hDv.cauchySeq).const_mul
      (3 / 2 * Real.sqrt (75 * C))
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
    have hd : (S.j (v p.1 - v p.2), r p.1 - r p.2) ∈ R.graph := by
      rw [map_sub]; exact R.graph.sub_mem (hr _) (hr _)
    have := S.upper_core a hD h hR hR' hd (R.graph.sub_mem (hy _) (hy _))
    rwa [map_sub, ← dist_eq_norm, ← dist_eq_norm] at this
  obtain ⟨r0, hr0⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨r0, closed_of_max hR.1 hr hjv hr0,
    le_of_tendsto_of_tendsto' hr0.norm (hDv.norm.const_mul _)
      fun n => S.upper_core a hD h hR hR' (hr n) (hy n)⟩

/-- The lower bound, from the upper bound for the adjoint root. -/
theorem lower {c : ℝ} (hc : 0 ≤ c) (hD : ∀ u, S.D u = 0 → u = 0)
    {R R' : H →ₗ.[ℂ] H} (hR : IsSqrtOp R (S.op a)) (hR' : IsSqrtOp R' (S.op a.adj))
    (hu : ∀ u, ∃ r, (S.j u, r) ∈ R'.graph ∧ ‖r‖ ≤ c * ‖S.D u‖) {x y : H} (h : (x, y) ∈ R.graph) :
    ∃ u, S.j u = x ∧ lam * ‖S.D u‖ ≤ c * ‖y‖ := by
  have hL := S.isMaximalAccretive_op a
  have hL' := S.isMaximalAccretive_op a.adj
  have hcore : ∀ (u : V) (r y : H), (S.j u, r) ∈ R.graph → (r, y) ∈ R.graph →
      lam * ‖S.D u‖ ≤ c * ‖r‖ := fun u r y h1 h2 => by
    obtain ⟨u', hu', hl⟩ := (S.mem_graph_op_iff a).1 ((hR.2 _ _).2 ⟨_, h1, h2⟩)
    obtain rfl := S.inj hu'
    obtain ⟨r', hr', hb⟩ := hu u'
    have h3 := a.low (S.D u')
    rw [hl u', hR.pairing hL hL' (S.op_inj a.adj hD) (S.op_pairing a) hR' h2 hr'] at h3
    have h4 : (⟪r, r'⟫_ℂ).re ≤ ‖r‖ * (c * ‖S.D u'‖) :=
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (by gcongr)
    rcases (norm_nonneg (S.D u')).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith) h0
  have hpos : ∀ n : ℕ, (0 : ℝ) < 2 ^ (-(n : ℤ)) := fun k => by positivity
  set v : ℕ → V := fun n => S.resV a (2 ^ (-(n : ℤ))) x with hv
  set r : ℕ → H := fun n => S.res a (2 ^ (-(n : ℤ))) y with hr
  have h1 : ∀ n, ∃ l, (S.j (v n), r n) ∈ R.graph ∧ (r n, l) ∈ R.graph := fun n => by
    obtain ⟨l, hl, hl'⟩ := S.res_solve a (hpos n) x
    obtain ⟨m, hm, hm'⟩ := S.res_solve a (hpos n) y
    exact ⟨l, hR.comm hL (hpos n) h hl hl' hm hm'⟩
  choose l hl hl' using h1
  have hx : Filter.Tendsto (fun n => S.j (v n)) Filter.atTop (𝓝 x) := S.res_tendsto a x
  have hy : Filter.Tendsto r Filter.atTop (𝓝 y) := S.res_tendsto a y
  have hcau : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 := (cauchySeq_iff_tendsto_dist_atTop_0.1 hx.cauchySeq).add
      ((cauchySeq_iff_tendsto_dist_atTop_0.1 hy.cauchySeq).const_mul (c / lam))
    rw [mul_zero, add_zero] at h0
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
    have hd : (S.j (v p.1 - v p.2), r p.1 - r p.2) ∈ R.graph := by
      rw [map_sub]; exact R.graph.sub_mem (hl _) (hl _)
    have h2 := hcore _ _ _ hd (R.graph.sub_mem (hl' _) (hl' _))
    have h3 : ‖S.D (v p.1 - v p.2)‖ ≤ c / lam * ‖r p.1 - r p.2‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ a.pos, mul_comm]; exact h2
    have h4 : ‖v p.1 - v p.2‖ ≤ ‖S.j (v p.1 - v p.2)‖ + ‖S.D (v p.1 - v p.2)‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [S.normSq]
      nlinarith [mul_nonneg (norm_nonneg (S.j (v p.1 - v p.2)))
        (norm_nonneg (S.D (v p.1 - v p.2)))]
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← map_sub]
    linarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨u, tendsto_nhds_unique ((S.j.continuous.tendsto u).comp hu) hx, ?_⟩
  exact le_of_tendsto_of_tendsto' (((S.D.continuous.tendsto u).comp hu).norm.const_mul lam)
    (hy.norm.const_mul c) fun n => hcore _ _ _ (hl n) (hl' n)

end FormSys

theorem Coeff.adj_adj {lam Lam : ℝ} (a : Coeff K lam Lam) : a.adj.adj = a := by
  cases a; simp [Coeff.adj]

/-- Section 3: the square function bounds for `L` and `L*` give the Kato estimate. -/
theorem kato_of_square (lam Lam : ℝ) (C : ℝ≥0) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (S : FormSys V H K) (a : Coeff K lam Lam), (∀ u, S.D u = 0 → u = 0) →
      (∀ x : V, ∑' k : ℤ, ‖S.theta a (2 ^ k) (S.D x)‖ₑ ^ 2 ≤ C * ‖S.D x‖ₑ ^ 2) →
      (∀ x : V, ∑' k : ℤ, ‖S.theta a.adj (2 ^ k) (S.D x)‖ₑ ^ 2 ≤ C * ‖S.D x‖ₑ ^ 2) →
      ∀ R, IsSqrtOp R (S.op a) → (R.domain : Set H) = Set.range S.j ∧
        ∀ (x : R.domain) (u : V), S.j u = x →
          C'⁻¹ * ‖S.D u‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C' * ‖S.D u‖ := by
  set c := 3 / 2 * Real.sqrt (75 * C) with hc
  have hc0 : 0 ≤ c := by positivity
  have hq : 0 ≤ c / |lam| := by positivity
  refine ⟨1 + c + c / |lam|, by positivity, fun S a hD h h' R hR => ?_⟩
  obtain ⟨R', hR', -⟩ := existsUnique_isSqrtOp (S.isMaximalAccretive_op a.adj) (S.op_inj a.adj hD)
  have hU := S.upper a hD h hR hR'
  have hU' := S.upper a.adj hD h' hR' (by rwa [a.adj_adj])
  have hLow := fun {x y : H} (hxy : (x, y) ∈ R.graph) => S.lower a hc0 hD hR hR' hU' hxy
  refine ⟨?_, fun x u hu => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨u, hu, -⟩ := hLow (R.mem_graph ⟨x, hx⟩)
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨r, hr, -⟩ := hU u
      exact LinearPMap.mem_domain_of_mem_graph hr
  · obtain ⟨r, hr, hb⟩ := hU u
    obtain ⟨u', hu', hb'⟩ := hLow (R.mem_graph x)
    obtain rfl := S.inj (hu'.trans hu.symm)
    obtain rfl : r = R x := snd_unique (hu ▸ hr) (R.mem_graph x)
    have h3 : ‖S.D u'‖ ≤ c / |lam| * ‖R x‖ := by
      rw [abs_of_pos a.pos, div_mul_eq_mul_div, le_div_iff₀ a.pos, mul_comm]; exact hb'
    have n1 := norm_nonneg (R x)
    have n2 := norm_nonneg (S.D u')
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc0 n1]
    · nlinarith [mul_nonneg hq n2]

end Kato
