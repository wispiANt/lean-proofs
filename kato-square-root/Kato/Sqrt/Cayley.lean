module

/- Existence, uniqueness and adjoints of maximal accretive square roots, by Cayley transforms.
 A maximal accretive `R` has graph `{((1-E)x, (1+E)x)}` with `‖E‖ ≤ 1`. If `C` is the
transform of `L`, then `R² = L` with domains exactly when `2E = C(1+E²)` and `CE = EC`; this
equation is solved by iterating `X ↦ C(1+X²)/2` from `0`, with the scalar majorant `C = 1`. -/
public import Kato.Form

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal Topology

noncomputable section

namespace Kato

/-- `R` is a maximal accretive square root of `L`, domains included. -/
def IsSqrtOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R L : H →ₗ.[ℂ] H) : Prop :=
  R.IsMaximalAccretive ∧
    ∀ x y : H, (x, y) ∈ L.graph ↔ ∃ z, (x, z) ∈ R.graph ∧ (z, y) ∈ R.graph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Accretive graphs -/

theorem re_nonneg {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {x y : H}
    (h : (x, y) ∈ R.graph) : 0 ≤ (⟪y, x⟫_ℂ).re := by
  obtain ⟨u, hu, hy⟩ := (LinearPMap.mem_graph_iff _).1 h
  simp only at hu hy
  rw [← hu, ← hy]
  exact hR.re_inner_nonneg u

theorem normSq_add_smul (x y : H) (t : ℝ) :
    ‖x + (t : ℂ) • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * (⟪y, x⟫_ℂ).re + t ^ 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) x ((t : ℂ) • y)
  rw [inner_smul_right, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have h2 : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  rw [h, ← h2]
  simp
  ring

theorem norm_le_add_smul {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {x y : H}
    (h : (x, y) ∈ R.graph) {t : ℝ} (ht : 0 ≤ t) : ‖x‖ ≤ ‖x + (t : ℂ) • y‖ := by
  have h1 := normSq_add_smul x y t
  have h2 := mul_nonneg ht (re_nonneg hR h)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (t * ‖y‖)]

/-- `x + t R x` determines `x`. -/
theorem solve_unique {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {x y x' y' : H}
    (h : (x, y) ∈ R.graph) (h' : (x', y') ∈ R.graph) {t : ℝ} (ht : 0 ≤ t)
    (he : x + (t : ℂ) • y = x' + (t : ℂ) • y') : x = x' := by
  have := norm_le_add_smul hR (R.graph.sub_mem h h') ht
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine this.trans (le_of_eq ?_)
  rw [norm_eq_zero, smul_sub, ← sub_eq_zero.2 he]
  abel

/-! ### Cayley transforms -/

/-- `{((1-E)x, (1+E)x)}`. -/
def cayG (E : H →L[ℂ] H) : Submodule ℂ (H × H) :=
  LinearMap.range ((1 - E).toLinearMap.prod (1 + E).toLinearMap)

theorem mem_cayG {E : H →L[ℂ] H} {x y : H} :
    (x, y) ∈ cayG E ↔ ∃ w, w - E w = x ∧ w + E w = y := by
  simp [cayG, Prod.ext_iff]

theorem mem_cayG' {E : H →L[ℂ] H} {x y : H} : (x, y) ∈ cayG E ↔ E (x + y) = y - x := by
  rw [mem_cayG]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    rw [show w - E w + (w + E w) = w + w by abel, map_add]; abel
  · intro h
    refine ⟨(2⁻¹ : ℂ) • (x + y), ?_, ?_⟩ <;> rw [map_smul, h] <;> module

theorem cayG_injective {E E' : H →L[ℂ] H} (h : cayG E = cayG E') : E = E' := by
  ext w
  have h1 : (w - E w, w + E w) ∈ cayG E' := h ▸ mem_cayG.2 ⟨w, rfl, rfl⟩
  rw [mem_cayG', show w - E w + (w + E w) = (2 : ℂ) • w by module,
    show w + E w - (w - E w) = (2 : ℂ) • E w by module, map_smul] at h1
  exact (smul_right_injective H (two_ne_zero (α := ℂ)) h1).symm

theorem exists_cayG {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) :
    ∃ E : H →L[ℂ] H, ‖E‖ ≤ 1 ∧ R.graph = cayG E := by
  have hs : ∀ f : H, ∃ p : H × H, p ∈ R.graph ∧ p.1 + p.2 = f := fun f => by
    obtain ⟨x, hx⟩ := hR.surjective_add_self f
    exact ⟨(x, R x), R.mem_graph x, by rw [← hx, add_comm]⟩
  choose p hp hpf using hs
  have hu : ∀ q ∈ R.graph, p (q.1 + q.2) = q := fun q hq => by
    have h1 : (p (q.1 + q.2)).1 = q.1 :=
      solve_unique hR (hp _) hq zero_le_one (by simpa using hpf (q.1 + q.2))
    have h2 := hpf (q.1 + q.2)
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)
  have hadd : ∀ f g, p (f + g) = p f + p g := fun f g => by
    rw [← hu _ (R.graph.add_mem (hp f) (hp g))]
    congr 1
    nth_rw 1 [← hpf f, ← hpf g]
    simp only [Prod.fst_add, Prod.snd_add]; abel
  have hsm : ∀ (c : ℂ) f, p (c • f) = c • p f := fun c f => by
    rw [← hu _ (R.graph.smul_mem c (hp f))]
    congr 1
    nth_rw 1 [← hpf f]
    simp
  let E0 : H →ₗ[ℂ] H :=
    { toFun := fun f => (p f).2 - (p f).1
      map_add' := fun f g => by simp only [hadd, Prod.fst_add, Prod.snd_add]; abel
      map_smul' := fun c f => by simp only [hsm, Prod.smul_fst, Prod.smul_snd, smul_sub,
        RingHom.id_apply] }
  have hb : ∀ f, ‖E0 f‖ ≤ 1 * ‖f‖ := fun f => by
    have h0 := re_nonneg hR (hp f)
    have h1 := normSq_add_smul (p f).1 (p f).2 1
    have h2 := normSq_add_smul (p f).1 (p f).2 (-1)
    rw [Complex.ofReal_one, one_smul, hpf] at h1
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg, norm_sub_rev] at h2
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    change ‖(p f).2 - (p f).1‖ ^ 2 ≤ _
    linarith
  refine ⟨E0.mkContinuous 1 hb, E0.mkContinuous_norm_le zero_le_one hb, ?_⟩
  ext ⟨x, y⟩
  rw [mem_cayG']
  change _ ↔ (p (x + y)).2 - (p (x + y)).1 = y - x
  constructor
  · intro h; rw [hu _ h]
  · intro h
    have h1 := hpf (x + y)
    have h2 : (p (x + y)).2 = y := by
      refine smul_right_injective H (two_ne_zero (α := ℂ)) ?_
      change (2 : ℂ) • (p (x + y)).2 = (2 : ℂ) • y
      calc _ = ((p (x + y)).2 - (p (x + y)).1) + ((p (x + y)).1 + (p (x + y)).2) := by module
        _ = _ := by rw [h, h1]; module
    have h3 : (p (x + y)).1 = x := by rw [h2] at h1; exact add_right_cancel h1
    have := hp (x + y)
    rwa [show p (x + y) = (x, y) from Prod.ext h3 h2] at this

theorem eq_zero_of_cayG {R : H →ₗ.[ℂ] H} {E : H →L[ℂ] H} (h : R.graph = cayG E) {x : H}
    (hx : E x = x) : x = 0 := by
  have h1 : ((0 : H), x + x) ∈ R.graph := h ▸ mem_cayG.2 ⟨x, by simp [hx], by simp [hx]⟩
  have h2 := R.graph_fst_eq_zero_snd h1 rfl
  rw [← two_smul ℂ] at h2
  simpa using h2

theorem exists_of_cayG {E : H →L[ℂ] H} (hE : ‖E‖ ≤ 1) (h1 : ∀ x, E x = x → x = 0) :
    ∃ R : H →ₗ.[ℂ] H, R.IsMaximalAccretive ∧ R.graph = cayG E := by
  have hg : (cayG E).toLinearPMap.graph = cayG E := by
    refine Submodule.toLinearPMap_graph_eq _ ?_
    rintro ⟨x, y⟩ h hx
    obtain ⟨w, hw, rfl⟩ := mem_cayG.1 h
    simp only at hx ⊢
    rw [hx, sub_eq_zero] at hw
    rw [← hw, h1 w hw.symm, add_zero]
  refine ⟨_, ⟨fun u => ?_, fun f => ?_⟩, hg⟩
  · have := LinearPMap.mem_graph _ u
    rw [hg] at this
    obtain ⟨w, hw, hw'⟩ := mem_cayG.1 this
    rw [← hw, ← hw']
    have h2 : ‖E w‖ ≤ ‖w‖ := by simpa using E.le_of_opNorm_le hE w
    have h3 : ‖E w‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
    have h4 : (⟪E w, w⟫_ℂ).re = (⟪w, E w⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have h5 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    have h6 : (⟪E w, E w⟫_ℂ).re = ‖E w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (E w)
    simp only [inner_add_left, inner_sub_right, RCLike.re_to_complex, Complex.add_re,
      Complex.sub_re]
    linarith
  · have h2 : ((2⁻¹ : ℂ) • f - E ((2⁻¹ : ℂ) • f), (2⁻¹ : ℂ) • f + E ((2⁻¹ : ℂ) • f)) ∈
        (cayG E).toLinearPMap.graph := by rw [hg]; exact mem_cayG.2 ⟨_, rfl, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (LinearPMap.mem_graph_iff _).1 h2
    refine ⟨u, ?_⟩
    simp only at hu hu' ⊢
    rw [hu, hu']; module

/-! ### The equation `2E = C(1+E²)` -/

/-- The scalar majorant `x ↦ (1+x²)/2`. -/
def maj : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + maj n ^ 2) / 2

theorem maj_mem (n : ℕ) : 0 ≤ maj n ∧ maj n ≤ 1 := by
  induction n with
  | zero => simp [maj]
  | succ n ih => constructor <;> simp only [maj] <;> nlinarith [ih.1, ih.2]

/-- The iteration `X ↦ C(1+X²)/2`. -/
def iter (C : H →L[ℂ] H) : ℕ → (H →L[ℂ] H)
  | 0 => 0
  | n + 1 => (2⁻¹ : ℂ) • (C * (1 + iter C n * iter C n))

theorem norm_iter_le {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) (n : ℕ) : ‖iter C n‖ ≤ maj n := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  induction n with
  | zero => simp [iter, maj]
  | succ n ih =>
    have h2 : ‖iter C n * iter C n‖ ≤ maj n * maj n :=
      (norm_mul_le _ _).trans (mul_le_mul ih ih (norm_nonneg _) (maj_mem n).1)
    have h3 : ‖C * (1 + iter C n * iter C n)‖ ≤ 1 * (1 + maj n * maj n) :=
      (norm_mul_le _ _).trans (mul_le_mul hC ((norm_add_le _ _).trans (add_le_add h1 h2))
        (norm_nonneg _) zero_le_one)
    simp only [iter, maj, norm_smul, norm_inv, Complex.norm_ofNat]
    linarith

theorem norm_iter_sub_le {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) (n : ℕ) :
    ‖iter C (n + 1) - iter C n‖ ≤ maj (n + 1) - maj n := by
  induction n with
  | zero => simpa [iter, maj] using norm_iter_le hC 1
  | succ n ih =>
    set X := iter C (n + 1) with hX
    set Y := iter C n with hY
    have hx := norm_iter_le hC (n + 1)
    have hy := norm_iter_le hC n
    have e : iter C (n + 2) - X = (2⁻¹ : ℂ) • (C * (X * (X - Y) + (X - Y) * Y)) := by
      rw [show iter C (n + 2) = (2⁻¹ : ℂ) • (C * (1 + X * X)) from rfl,
        show X = (2⁻¹ : ℂ) • (C * (1 + Y * Y)) from rfl, ← smul_sub, ← mul_sub]
      rw [← show X = (2⁻¹ : ℂ) • (C * (1 + Y * Y)) from rfl]
      congr 2; noncomm_ring
    have h1 := (norm_mul_le X (X - Y)).trans
      (mul_le_mul hx ih (norm_nonneg _) (maj_mem _).1)
    have h2 := (norm_mul_le (X - Y) Y).trans
      (mul_le_mul ih hy (norm_nonneg _) ((norm_nonneg _).trans ih))
    have h3 := (norm_mul_le C (X * (X - Y) + (X - Y) * Y)).trans
      (mul_le_mul hC ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) zero_le_one)
    change ‖iter C (n + 2) - X‖ ≤ _
    rw [e, norm_smul, norm_inv, Complex.norm_ofNat]
    have e1 : maj (n + 1 + 1) = (1 + maj (n + 1) ^ 2) / 2 := rfl
    have e2 : maj (n + 1) = (1 + maj n ^ 2) / 2 := rfl
    have e3 : maj (n + 1 + 1) - maj (n + 1) =
        (maj (n + 1) ^ 2 - maj n ^ 2) / 2 := by rw [e1]; nth_rw 2 [e2]; ring
    rw [e3]
    nlinarith

variable [CompleteSpace H]

theorem exists_root {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) : ∃ E : H →L[ℂ] H, ‖E‖ ≤ 1 ∧
    (2 : ℂ) • E = C * (1 + E * E) ∧ ∀ X, Commute X C → Commute X E := by
  have hs : Summable fun n => maj (n + 1) - maj n := by
    refine summable_of_sum_range_le (c := 1)
      (fun n => (norm_nonneg _).trans (norm_iter_sub_le hC n)) fun n => ?_
    rw [Finset.sum_range_sub]
    simpa [maj] using (maj_mem n).2
  have hc : CauchySeq (iter C) := by
    refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) hs
    rw [dist_comm, dist_eq_norm]
    exact norm_iter_sub_le hC n
  obtain ⟨E, hE⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨E, le_of_tendsto' hE.norm fun n => (norm_iter_le hC n).trans (maj_mem n).2, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => iter C (n + 1)) Filter.atTop
        (𝓝 ((2⁻¹ : ℂ) • (C * (1 + E * E)))) :=
      ((tendsto_const_nhds.add (hE.mul hE)).const_mul C).const_smul _
    have h2 := tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).2 hE) h1
    calc (2 : ℂ) • E = (2 : ℂ) • (2⁻¹ : ℂ) • (C * (1 + E * E)) := congrArg _ h2
      _ = _ := by rw [smul_smul]; simp
  · intro X hX
    have hn : ∀ n, Commute X (iter C n) := fun n => by
      induction n with
      | zero => exact Commute.zero_right _
      | succ n ih =>
        exact (hX.mul_right ((Commute.one_right _).add_right (ih.mul_right ih))).smul_right _
    exact tendsto_nhds_unique (hE.const_mul X)
      ((hE.mul_const X).congr fun n => (hn n).eq.symm)

omit [CompleteSpace H] in
/-- The equation gives the square relation. -/
theorem sq_of_eq {C E : H →L[ℂ] H} (h : (2 : ℂ) • E = C * (1 + E * E)) (hc : Commute C E)
    (x y : H) : (x, y) ∈ cayG C ↔ ∃ z, (x, z) ∈ cayG E ∧ (z, y) ∈ cayG E := by
  have h' : ∀ v, (2 : ℂ) • E v = C v + C (E (E v)) := fun v => by
    simpa using congrArg (fun T : H →L[ℂ] H => T v) h
  have hcc : ∀ v, C (E v) = E (C v) := fun v => congrArg (fun T : H →L[ℂ] H => T v) hc.eq
  constructor
  · intro hxy
    obtain ⟨w, rfl, rfl⟩ := mem_cayG.1 hxy
    -- `v = (1 - EC/2) w` solves `(1 + E²) v = w`.
    obtain ⟨v, hv⟩ : ∃ v, v + E (E v) = w := by
      refine ⟨w - (2⁻¹ : ℂ) • E (C w), ?_⟩
      have h1 := congrArg E (h' w)
      simp only [map_add, map_smul, hcc] at h1
      simp only [map_sub, map_smul]
      have h2 : E (E w) = (2⁻¹ : ℂ) • (E (C w) + E (E (E (C w)))) := by
        rw [← h1, smul_smul]; simp
      nth_rw 1 [h2]; module
    have hCw : C w = (2 : ℂ) • E v := by rw [← hv, map_add, ← h' v]
    refine ⟨v - E (E v), mem_cayG.2 ⟨v - E v, ?_, ?_⟩, mem_cayG.2 ⟨v + E v, ?_, ?_⟩⟩ <;>
      (try rw [hCw, ← hv]) <;> simp only [map_sub, map_add] <;> module
  · rintro ⟨z, h1, h2⟩
    obtain ⟨a, ha, ha'⟩ := mem_cayG.1 h1
    obtain ⟨b, hb, hb'⟩ := mem_cayG.1 h2
    have e : a + E a = b - E b := ha'.trans hb.symm
    set v := (2⁻¹ : ℂ) • (a + b) with hv
    have e1 : E v = (2⁻¹ : ℂ) • (b - a) := by
      rw [hv, map_smul, map_add]
      congr 1
      rw [← sub_eq_zero] at e ⊢; rw [← e]; abel
    have e2 : a = v - E v := by rw [e1, hv]; module
    have e3 : b = v + E v := by rw [e1, hv]; module
    refine mem_cayG.2 ⟨v + E (E v), ?_, ?_⟩
    · rw [map_add, ← h' v, ← ha, e2]; simp only [map_sub]; module
    · rw [map_add, ← h' v, ← hb', e3]; simp only [map_add]; module

omit [CompleteSpace H] in
/-- The square relation gives the equation. -/
theorem eq_of_sq {C E : H →L[ℂ] H}
    (h : ∀ x y : H, (x, y) ∈ cayG C ↔ ∃ z, (x, z) ∈ cayG E ∧ (z, y) ∈ cayG E) :
    (2 : ℂ) • E = C * (1 + E * E) ∧ Commute C E := by
  have h' : ∀ v, (2 : ℂ) • E v = C (v + E (E v)) := fun v => by
    have h1 : ((v - E v) - E (v - E v), (v + E v) + E (v + E v)) ∈ cayG C :=
      (h _ _).2 ⟨v - E (E v), mem_cayG.2 ⟨v - E v, rfl, by simp only [map_sub]; abel⟩,
        mem_cayG.2 ⟨v + E v, by simp only [map_add]; abel, rfl⟩⟩
    rw [mem_cayG'] at h1
    have e : v - E v - E (v - E v) + (v + E v + E (v + E v)) = (2 : ℂ) • (v + E (E v)) := by
      simp only [map_sub, map_add]; module
    rw [e, map_smul] at h1
    refine smul_right_injective H (two_ne_zero (α := ℂ)) ?_
    change (2 : ℂ) • (2 : ℂ) • E v = (2 : ℂ) • C (v + E (E v))
    rw [h1]; simp only [map_sub, map_add]; module
  refine ⟨by ext v; simpa using h' v, ?_⟩
  ext w
  change C (E w) = E (C w)
  obtain ⟨z, h1, h2⟩ := (h _ _).1 (mem_cayG.2 ⟨w, rfl, rfl⟩)
  obtain ⟨a, ha, ha'⟩ := mem_cayG.1 h1
  obtain ⟨b, hb, hb'⟩ := mem_cayG.1 h2
  have e : a + E a = b - E b := ha'.trans hb.symm
  set v := (2⁻¹ : ℂ) • (a + b) with hv
  have e1 : E v = (2⁻¹ : ℂ) • (b - a) := by
    rw [hv, map_smul, map_add]
    congr 1
    rw [← sub_eq_zero] at e ⊢; rw [← e]; abel
  have e2 : a = v - E v := by rw [e1, hv]; module
  have e3 : b = v + E v := by rw [e1, hv]; module
  have hw : w = v + E (E v) := by
    refine smul_right_injective H (two_ne_zero (α := ℂ)) ?_
    change (2 : ℂ) • w = (2 : ℂ) • (v + E (E v))
    calc (2 : ℂ) • w = (w - C w) + (w + C w) := by module
      _ = _ := by rw [← ha, ← hb', e2, e3]; simp only [map_sub, map_add]; module
  have e4 : C w = (2 : ℂ) • E v := by rw [hw, ← h' v]
  rw [e4, map_smul, h' (E v), hw, map_add]

omit [CompleteSpace H] in
theorem fix_of_eq {C E : H →L[ℂ] H} (h : (2 : ℂ) • E = C * (1 + E * E)) {x : H} (hx : E x = x) :
    C x = x := by
  have : (2 : ℂ) • E x = C (x + E (E x)) := by
    simpa using congrArg (fun T : H →L[ℂ] H => T x) h
  rw [hx, hx, ← two_smul ℂ x, map_smul] at this
  exact (smul_right_injective H (two_ne_zero (α := ℂ)) this).symm

omit [CompleteSpace H] in
theorem root_unique {C E F : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) (hE : ‖E‖ ≤ 1) (hF : ‖F‖ ≤ 1)
    (h1 : ∀ x, C x = x → x = 0) (h2 : ∀ x, C x = -x → x = 0)
    (eE : (2 : ℂ) • E = C * (1 + E * E)) (eF : (2 : ℂ) • F = C * (1 + F * F))
    (hCE : Commute C E) (hEF : Commute E F) : E = F := by
  ext x
  rw [← sub_eq_zero]
  set v := E x - F x with hv
  have hcc : ∀ v, E (F v) = F (E v) := fun v => congrArg (fun T : H →L[ℂ] H => T v) hEF.eq
  have eE' : ∀ v, (2 : ℂ) • E v = C (v + E (E v)) := fun v => by
    simpa using congrArg (fun T : H →L[ℂ] H => T v) eE
  have eF' : ∀ v, (2 : ℂ) • F v = C (v + F (F v)) := fun v => by
    simpa using congrArg (fun T : H →L[ℂ] H => T v) eF
  have k1 : (2 : ℂ) • v = C (E v + F v) := by
    rw [hv, smul_sub, eE', eF', ← map_sub]
    congr 1; simp only [map_sub, hcc]; abel
  have nE : ‖E v‖ ≤ ‖v‖ := by simpa using E.le_of_opNorm_le hE v
  have nF : ‖F v‖ ≤ ‖v‖ := by simpa using F.le_of_opNorm_le hF v
  have nC : 2 * ‖v‖ ≤ ‖E v + F v‖ := by
    have := C.le_of_opNorm_le hC (E v + F v)
    rw [← k1, norm_smul] at this
    simpa using this
  have hp := parallelogram_law_with_norm ℂ (E v) (F v)
  have k2 : E v = F v := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    nlinarith [norm_nonneg v, norm_nonneg (E v - F v), norm_nonneg (E v), norm_nonneg (F v)]
  have k3 : v = C (E v) := by
    rw [← k2, ← two_smul ℂ, map_smul] at k1
    exact smul_right_injective H (two_ne_zero (α := ℂ)) k1
  have k4 : E v = C v := by
    have := eE' v
    have hc : C (E (E v)) = E (C (E v)) := congrArg (fun T : H →L[ℂ] H => T (E v)) hCE.eq
    rw [map_add, hc, ← k3, two_smul] at this
    exact add_right_cancel this
  rw [k4] at k3
  have k5 : v + C v = 0 := h1 _ (by rw [map_add, ← k3, add_comm])
  exact h2 v (eq_neg_of_add_eq_zero_right k5)

/-! ### Square roots -/

omit [CompleteSpace H] in
/-- The transform of an injective maximal accretive `L`. -/
theorem fix_neg_of_inj {L : H →ₗ.[ℂ] H} {C : H →L[ℂ] H} (h : L.graph = cayG C)
    (hinj : ∀ x : L.domain, L x = 0 → (x : H) = 0) {x : H} (hx : C x = -x) : x = 0 := by
  have h1 : (x + x, (0 : H)) ∈ L.graph := h ▸ mem_cayG.2 ⟨x, by simp [hx], by simp [hx]⟩
  obtain ⟨u, hu, hu'⟩ := (LinearPMap.mem_graph_iff _).1 h1
  have h2 := hinj u hu'
  rw [hu] at h2
  simp only at h2
  rw [← two_smul ℂ] at h2
  simpa using h2

omit [CompleteSpace H] in
/-- A bounded solution of the equation is the transform of a square root. -/
theorem isSqrtOp_of_eq {L : H →ₗ.[ℂ] H} {C E : H →L[ℂ] H} (h : L.graph = cayG C)
    (hE : ‖E‖ ≤ 1) (e : (2 : ℂ) • E = C * (1 + E * E)) (hc : Commute C E) :
    ∃ R, IsSqrtOp R L ∧ R.graph = cayG E := by
  obtain ⟨R, hR, hg⟩ := exists_of_cayG hE fun x hx => eq_zero_of_cayG h (fix_of_eq e hx)
  exact ⟨R, ⟨hR, by rw [h, hg]; exact sq_of_eq e hc⟩, hg⟩

theorem existsUnique_isSqrtOp' {L : H →ₗ.[ℂ] H} (hL : L.IsMaximalAccretive)
    (hinj : ∀ x : L.domain, L x = 0 → (x : H) = 0) : ∃! R, IsSqrtOp R L := by
  obtain ⟨C, hC, hg⟩ := exists_cayG hL
  obtain ⟨E, hE, e, hc⟩ := exists_root hC
  obtain ⟨R, hR, hRg⟩ := isSqrtOp_of_eq hg hE e (hc C (Commute.refl C))
  refine ⟨R, hR, fun R' hR' => ?_⟩
  obtain ⟨F, hF, hFg⟩ := exists_cayG hR'.1
  have h2 := hR'.2
  rw [hg, hFg] at h2
  obtain ⟨eF, hCF⟩ := eq_of_sq h2
  refine LinearPMap.eq_of_eq_graph ?_
  rw [hRg, hFg, root_unique hC hE hF (fun x => eq_zero_of_cayG hg)
    (fun x => fix_neg_of_inj hg hinj) e eF (hc C (Commute.refl C)) (hc F hCF.symm).symm]

/-- Roots of formally adjoint maximal accretive operators are formally adjoint. -/
theorem IsSqrtOp.pairing {L L' R R' : H →ₗ.[ℂ] H} (hL : L.IsMaximalAccretive)
    (hL' : L'.IsMaximalAccretive) (hinj' : ∀ x : L'.domain, L' x = 0 → (x : H) = 0)
    (hp : ∀ x y x' y', (x, y) ∈ L.graph → (x', y') ∈ L'.graph → ⟪y, x'⟫_ℂ = ⟪x, y'⟫_ℂ)
    (hR : IsSqrtOp R L) (hR' : IsSqrtOp R' L') {x y x' y' : H} (h : (x, y) ∈ R.graph)
    (h' : (x', y') ∈ R'.graph) : ⟪y, x'⟫_ℂ = ⟪x, y'⟫_ℂ := by
  obtain ⟨C, hC, hg⟩ := exists_cayG hL
  obtain ⟨C', hC', hg'⟩ := exists_cayG hL'
  obtain ⟨E, hE, hRg⟩ := exists_cayG hR.1
  have h2 := hR.2
  rw [hg, hRg] at h2
  obtain ⟨e, hc⟩ := eq_of_sq h2
  have hCC : C' = ContinuousLinearMap.adjoint C := by
    refine (ContinuousLinearMap.eq_adjoint_iff C' C).2 fun w' w => ?_
    have := hp _ _ _ _ (hg ▸ mem_cayG.2 ⟨w, rfl, rfl⟩) (hg' ▸ mem_cayG.2 ⟨w', rfl, rfl⟩)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at this
    have h3 : ⟪C w, w'⟫_ℂ = ⟪w, C' w'⟫_ℂ := by linear_combination this / 2
    rw [← inner_conj_symm, ← h3, inner_conj_symm]
  have hc' : Commute C' (star E) := by
    rw [hCC, ← ContinuousLinearMap.star_eq_adjoint]; exact hc.star_star
  have e' : (2 : ℂ) • star E = C' * (1 + star E * star E) := by
    have := congrArg star e
    rw [star_smul, star_mul, star_add, star_mul, star_one] at this
    rw [((Commute.one_right C').add_right (hc'.mul_right hc')).eq, hCC,
      ← ContinuousLinearMap.star_eq_adjoint, ← this]
    simp
  obtain ⟨R'', hR'', hg''⟩ := isSqrtOp_of_eq hg' (by rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact hE) e' hc'
  rw [(existsUnique_isSqrtOp' hL' hinj').unique hR' hR'', hg''] at h'
  rw [hRg] at h
  obtain ⟨w, rfl, rfl⟩ := mem_cayG.1 h
  obtain ⟨w', rfl, rfl⟩ := mem_cayG.1 h'
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, map_add, map_sub]
  ring

end Kato
