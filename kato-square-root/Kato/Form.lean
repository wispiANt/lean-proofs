module

/- Abstract forms: weak solutions, resolvents `R_t`, `Θ_t`. informal-proof.md sections 0, 1 and 4ab. -/
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Accretive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal

noncomputable section

namespace Kato

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Abstract model of `V = H¹`, `j : V → L²` the inclusion and `D = ∇`. -/
structure FormSys (V H K : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] where
  j : V →L[ℂ] H
  D : V →L[ℂ] K
  inj : Function.Injective j
  dense : DenseRange j
  normSq : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ‖D u‖ ^ 2

/-- Abstract elliptic coefficients on `K`. -/
structure Coeff (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (lam Lam : ℝ) where
  M : K →L[ℂ] K
  pos : 0 < lam
  low : ∀ F, lam * ‖F‖ ^ 2 ≤ (⟪M F, F⟫_ℂ).re
  up : ‖M‖ ≤ Lam

/-- The identity coefficients (Laplacian). -/
def Coeff.one (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Coeff K 1 1 where
  M := ContinuousLinearMap.id ℂ K
  pos := one_pos
  low F := by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  up := ContinuousLinearMap.norm_id_le

/-- The adjoint coefficients. -/
def Coeff.adj {lam Lam : ℝ} (a : Coeff K lam Lam) : Coeff K lam Lam where
  M := ContinuousLinearMap.adjoint a.M
  pos := a.pos
  low F := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, Complex.conj_re]
    exact a.low F
  up := by simpa using a.up

omit [CompleteSpace K] in
theorem Coeff.Lam_nonneg {lam Lam : ℝ} (a : Coeff K lam Lam) : 0 ≤ Lam :=
  (norm_nonneg _).trans a.up

omit [CompleteSpace K] in
theorem Coeff.norm_M_le {lam Lam : ℝ} (a : Coeff K lam Lam) (F : K) : ‖a.M F‖ ≤ Lam * ‖F‖ :=
  a.M.le_of_opNorm_le a.up F

namespace FormSys

variable (S : FormSys V H K) {lam Lam : ℝ} (a : Coeff K lam Lam)

/-- `w` solves `w + t² L w = f + t D* F` weakly. -/
def IsWeakSol (t : ℝ) (f : H) (F : K) (w : V) : Prop :=
  ∀ v, ⟪S.j w, S.j v⟫_ℂ + (t : ℂ) ^ 2 * ⟪a.M (S.D w), S.D v⟫_ℂ = ⟪f, S.j v⟫_ℂ + t * ⟪F, S.D v⟫_ℂ

/-- The coercive operator on `V` behind (W). -/
def lhs (t : ℝ) : V →L[ℂ] V :=
  ContinuousLinearMap.adjoint S.j ∘L S.j +
    ((t : ℂ) ^ 2) • (ContinuousLinearMap.adjoint S.D ∘L a.M ∘L S.D)

/-- `f ↦ (1 + t²L)⁻¹ f` into `V`. -/
def resV (t : ℝ) : H →L[ℂ] V := Ring.inverse (S.lhs a t) ∘L ContinuousLinearMap.adjoint S.j

/-- `F ↦ (1 + t²L)⁻¹ t D* F` into `V`. -/
def divV (t : ℝ) : K →L[ℂ] V :=
  (t : ℂ) • (Ring.inverse (S.lhs a t) ∘L ContinuousLinearMap.adjoint S.D)

/-- `R_t = (1 + t²L)⁻¹` on `H`. -/
def res (t : ℝ) : H →L[ℂ] H := S.j ∘L S.resV a t

/-- `Θ_t = (1 + t²L)⁻¹ t D* M`. -/
def theta (t : ℝ) : K →L[ℂ] H := S.j ∘L S.divV a t ∘L a.M

/-- The form `⟪M D u, D v⟫`. -/
def form : V →L⋆[ℂ] V →L[ℂ] ℂ := (innerSL ℂ).bilinearComp (a.M ∘L S.D) S.D

@[simp] theorem form_apply (u v : V) : S.form a u v = ⟪a.M (S.D u), S.D v⟫_ℂ := by simp [form]

/-- The operator `L` of the form. -/
def op : H →ₗ.[ℂ] H := ContinuousLinearMap.closedFormOperator S.j S.inj S.dense (S.form a)

/-! ### Weak equation -/

theorem inner_lhs (t : ℝ) (w v : V) :
    ⟪S.lhs a t w, v⟫_ℂ = ⟪S.j w, S.j v⟫_ℂ + (t : ℂ) ^ 2 * ⟪a.M (S.D w), S.D v⟫_ℂ := by
  simp only [lhs, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left, map_pow,
    Complex.conj_ofReal]

theorem isWeakSol_iff {t : ℝ} {f : H} {F : K} {w : V} : S.IsWeakSol a t f F w ↔
    S.lhs a t w = ContinuousLinearMap.adjoint S.j f +
      (t : ℂ) • ContinuousLinearMap.adjoint S.D F := by
  refine ⟨fun h => ext_inner_right ℂ fun v => ?_, fun h v => ?_⟩
  · rw [inner_lhs, h v, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal]
  · rw [← inner_lhs, h, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal]

theorem re_lhs_ge (t : ℝ) (w : V) :
    ‖S.j w‖ ^ 2 + t ^ 2 * (lam * ‖S.D w‖ ^ 2) ≤ (⟪S.lhs a t w, w⟫_ℂ).re := by
  rw [inner_lhs, ← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul]
  have h1 : (⟪S.j w, S.j w⟫_ℂ).re = ‖S.j w‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (S.j w)
  rw [h1]
  have := mul_le_mul_of_nonneg_left (a.low (S.D w)) (sq_nonneg t)
  linarith

theorem isUnit_lhs {t : ℝ} (ht : 0 < t) : IsUnit (S.lhs a t) := by
  have hc : 0 < min 1 (t ^ 2 * lam) := lt_min one_pos (by have := a.pos; positivity)
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := ⟨min 1 (t ^ 2 * lam), hc.le⟩) hc fun x => ?_
  refine le_trans ?_ ((S.re_lhs_ge a t x).trans (Complex.re_le_norm _))
  change ‖x‖ ^ 2 * min 1 (t ^ 2 * lam) ≤ _
  rw [S.normSq]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left 1 (t ^ 2 * lam)) (sq_nonneg ‖S.j x‖)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (t ^ 2 * lam)) (sq_nonneg ‖S.D x‖)
  linarith

theorem lhs_inverse {t : ℝ} (ht : 0 < t) (x : V) : S.lhs a t (Ring.inverse (S.lhs a t) x) = x :=
  congr($(Ring.mul_inverse_cancel _ (S.isUnit_lhs a ht)) x)

theorem inverse_lhs {t : ℝ} (ht : 0 < t) (x : V) : Ring.inverse (S.lhs a t) (S.lhs a t x) = x :=
  congr($(Ring.inverse_mul_cancel _ (S.isUnit_lhs a ht)) x)

/-! ### Resolvents, the operator L and telescoping bounds -/

theorem isWeakSol_resV {t : ℝ} (ht : 0 < t) (f : H) : S.IsWeakSol a t f 0 (S.resV a t f) := by
  rw [isWeakSol_iff, resV, ContinuousLinearMap.comp_apply, lhs_inverse S a ht]
  simp

theorem isWeakSol_divV {t : ℝ} (ht : 0 < t) (F : K) : S.IsWeakSol a t 0 F (S.divV a t F) := by
  rw [isWeakSol_iff, divV, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    lhs_inverse S a ht]
  simp

theorem IsWeakSol.unique {t : ℝ} (ht : 0 < t) {f : H} {F : K} {w w' : V}
    (h : S.IsWeakSol a t f F w) (h' : S.IsWeakSol a t f F w') : w = w' := by
  rw [isWeakSol_iff] at h h'
  rw [← S.inverse_lhs a ht w, h, ← h', S.inverse_lhs a ht]

variable {S a} in
/-- The energy inequality. -/
theorem IsWeakSol.energy {t : ℝ} {f : H} {F : K} {w : V} (h : S.IsWeakSol a t f F w) :
    ‖S.j w‖ ^ 2 + t ^ 2 * (lam * ‖S.D w‖ ^ 2) ≤ ‖f‖ * ‖S.j w‖ + |t| * (‖F‖ * ‖S.D w‖) := by
  refine (S.re_lhs_ge a t w).trans ?_
  rw [inner_lhs, h w]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr <;> exact norm_inner_le_norm _ _

variable {S a} in
theorem IsWeakSol.re_nonneg {t : ℝ} {f : H} {w : V} (h : S.IsWeakSol a t f 0 w) :
    0 ≤ (⟪f, S.j w⟫_ℂ).re := by
  have h1 := S.re_lhs_ge a t w
  rw [inner_lhs, h w, inner_zero_left, mul_zero, add_zero] at h1
  exact le_trans (by have := a.pos; positivity) h1

variable {S a} in
theorem IsWeakSol.norm_le_of_zero {t : ℝ} {F : K} {w : V} (h : S.IsWeakSol a t 0 F w) :
    ‖S.j w‖ ≤ ‖F‖ / Real.sqrt lam := by
  have h1 := h.energy
  have hl := a.pos
  rw [norm_zero, zero_mul, zero_add] at h1
  refine Real.le_sqrt_of_sq_le (y := ‖F‖ ^ 2 / lam) ?_ |>.trans_eq ?_
  · rw [le_div_iff₀ hl]
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    rw [← sq_abs t] at h2
    nlinarith [sq_nonneg (lam * (|t| * ‖S.D w‖) - ‖F‖ / 2), sq_nonneg ‖F‖]
  · rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem norm_res_le {t : ℝ} (ht : 0 < t) (f : H) : ‖S.res a t f‖ ≤ ‖f‖ := by
  have h := (S.isWeakSol_resV a ht f).energy
  rw [norm_zero, zero_mul, mul_zero, add_zero] at h
  change ‖S.j (S.resV a t f)‖ ≤ _
  have := a.pos
  have h2 : 0 ≤ t ^ 2 * (lam * ‖S.D (S.resV a t f)‖ ^ 2) := by positivity
  by_contra hc
  nlinarith [norm_nonneg f, norm_nonneg (S.j (S.resV a t f))]

theorem norm_theta_le {t : ℝ} (ht : 0 < t) (F : K) :
    ‖S.theta a t F‖ ≤ Lam / Real.sqrt lam * ‖F‖ := by
  have h := (S.isWeakSol_divV a ht (a.M F)).norm_le_of_zero
  exact h.trans (by
    rw [div_mul_eq_mul_div]
    gcongr
    exact a.norm_M_le F)

/-- 1b: `t Θ_t D y = y - R_t y`. -/
theorem smul_theta_D {t : ℝ} (ht : 0 < t) (y : V) :
    (t : ℂ) • S.theta a t (S.D y) = S.j y - S.res a t (S.j y) := by
  have h : S.IsWeakSol a t (S.j y) 0 (y - (t : ℂ) • S.divV a t (a.M (S.D y))) := fun v => by
    have h1 := S.isWeakSol_divV a ht (a.M (S.D y)) v
    simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
      inner_zero_left] at h1 ⊢
    linear_combination -(t : ℂ) * h1
  have h2 := congrArg S.j (h.unique S a ht (S.isWeakSol_resV a ht (S.j y)))
  change _ = S.j y - S.j (S.resV a t (S.j y))
  rw [← h2, map_sub, map_smul, sub_sub_cancel]
  rfl

theorem isMaximalAccretive_op : (S.op a).IsMaximalAccretive := by
  refine ContinuousLinearMap.isMaximalAccretive_closedFormOperator S.j S.inj S.dense (S.form a)
    (fun u => ?_) (ω := lam) (c := lam) a.pos fun u => ?_
  · rw [form_apply]
    exact le_trans (by have := a.pos; positivity) (a.low (S.D u))
  · rw [form_apply, S.normSq, mul_add, add_comm]
    exact add_le_add_left (a.low (S.D u)) _

/-- Membership in the graph of `L`. -/
theorem mem_graph_op_iff {x y : H} : (x, y) ∈ (S.op a).graph ↔
    ∃ u : V, S.j u = x ∧ ∀ v, ⟪a.M (S.D u), S.D v⟫_ℂ = ⟪y, S.j v⟫_ℂ := by
  simp only [op, ContinuousLinearMap.mem_graph_closedFormOperator_iff, form_apply]

/-- `R_t f` lies in `D(L)` and `t² L R_t f = f - R_t f`. -/
theorem res_mem_graph {t : ℝ} (ht : 0 < t) (f : H) :
    (S.res a t f, ((t : ℂ) ^ 2)⁻¹ • (f - S.res a t f)) ∈ (S.op a).graph := by
  refine (S.mem_graph_op_iff a).2 ⟨S.resV a t f, rfl, fun v => ?_⟩
  have h := S.isWeakSol_resV a ht f v
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
  rw [inner_zero_left, mul_zero, add_zero] at h
  rw [inner_smul_left, inner_sub_left, map_inv₀, map_pow, Complex.conj_ofReal, ← h]
  change _ = _ * (_ - ⟪S.j (S.resV a t f), S.j v⟫_ℂ)
  field_simp
  ring

/-- 1c: `Θ_t D u = t R_t L u` for `u ∈ D(L)`. -/
theorem theta_D_of_mem_graph {t : ℝ} (ht : 0 < t) {u : V} {y : H}
    (h : (S.j u, y) ∈ (S.op a).graph) : S.theta a t (S.D u) = (t : ℂ) • S.res a t y := by
  obtain ⟨u', hu', hy⟩ := (S.mem_graph_op_iff a).1 h
  obtain rfl := S.inj hu'
  have h1 : S.IsWeakSol a t 0 (a.M (S.D u')) ((t : ℂ) • S.resV a t y) := fun v => by
    have h2 := S.isWeakSol_resV a ht y v
    simp only [map_smul, inner_smul_left, Complex.conj_ofReal, inner_zero_left, hy] at h2 ⊢
    linear_combination (t : ℂ) * h2
  have h3 := congrArg S.j ((S.isWeakSol_divV a ht (a.M (S.D u'))).unique S a ht h1)
  rw [map_smul] at h3
  exact h3

theorem adjoint_res {t : ℝ} (ht : 0 < t) :
    ContinuousLinearMap.adjoint (S.res a t) = S.res a.adj t := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f => ?_).symm
  have h := S.isWeakSol_resV a ht f (S.resV a.adj t g)
  have h' := S.isWeakSol_resV a.adj ht g (S.resV a t f)
  rw [inner_zero_left, mul_zero, add_zero] at h h'
  change ⟪S.j (S.resV a.adj t g), f⟫_ℂ = ⟪g, S.j (S.resV a t f)⟫_ℂ
  rw [← h', ← inner_conj_symm, ← h, map_add, map_mul, inner_conj_symm, inner_conj_symm, map_pow,
    Complex.conj_ofReal]
  congr 2
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

/-- 1d. -/
theorem norm_res_sub_le {t : ℝ} (ht : 0 < t) (g : V) :
    ‖S.res a t (S.j g) - S.j g‖ ≤ Lam / Real.sqrt lam * t * ‖S.D g‖ ∧
      ‖S.D (S.resV a t (S.j g) - g)‖ ≤ Lam / lam * ‖S.D g‖ := by
  set d := S.resV a t (S.j g) - g with hd
  have h : S.IsWeakSol a t 0 (-(t : ℂ) • a.M (S.D g)) d := fun v => by
    have h2 := S.isWeakSol_resV a ht (S.j g) v
    simp only [hd, map_sub, inner_sub_left, inner_smul_left, Complex.conj_ofReal, map_neg,
      inner_zero_left] at h2 ⊢
    linear_combination h2
  have hF : ‖-(t : ℂ) • a.M (S.D g)‖ ≤ t * (Lam * ‖S.D g‖) := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (a.norm_M_le _) ht.le
  have hl := a.pos
  constructor
  · have h1 := h.norm_le_of_zero
    have h3 : S.res a t (S.j g) - S.j g = S.j d := by rw [hd, map_sub]; rfl
    rw [h3]
    calc ‖S.j d‖ ≤ _ := h1
      _ ≤ t * (Lam * ‖S.D g‖) / Real.sqrt lam := by gcongr
      _ = _ := by ring
  · have h1 := h.energy
    rw [norm_zero, zero_mul, zero_add, abs_of_pos ht] at h1
    have h4 : t ^ 2 * (lam * ‖S.D d‖ ^ 2) ≤ t ^ 2 * (Lam * ‖S.D g‖ * ‖S.D d‖) := by
      have := mul_le_mul_of_nonneg_right hF (norm_nonneg (S.D d))
      have := mul_le_mul_of_nonneg_left this ht.le
      nlinarith [sq_nonneg ‖S.j d‖]
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    by_contra hc
    have h0 : 0 < ‖S.D d‖ := by
      by_contra h0
      have h0 : ‖S.D d‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [h0, zero_mul] at hc
      exact hc (mul_nonneg a.Lam_nonneg (norm_nonneg _))
    nlinarith

/-- 1e: `D(L)` is dense in `V`. -/
theorem dense_dom : Dense {u : V | S.j u ∈ (S.op a).domain} := by
  change Dense (((S.op a).domain.comap (S.j : V →ₗ[ℂ] H) : Submodule ℂ V) : Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  set T := Ring.inverse (S.lhs a 1)
  have h0 : ContinuousLinearMap.adjoint T x = 0 := by
    refine S.inj ?_
    rw [map_zero]
    refine ext_inner_left ℂ fun f => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    refine hx (S.resV a 1 f) ?_
    obtain ⟨u, hu, -⟩ := (LinearPMap.mem_graph_iff _).1 (S.res_mem_graph a one_pos f)
    have h2 : (u : H) = S.res a 1 f := hu
    exact (h2 ▸ u.2 : S.res a 1 f ∈ (S.op a).domain)
  refine ext_inner_left ℂ fun y => ?_
  rw [← S.inverse_lhs a one_pos y, ← ContinuousLinearMap.adjoint_inner_right, h0,
    inner_zero_right, inner_zero_right]

theorem dense_op : Dense ((S.op a).domain : Set H) :=
  (S.dense.dense_image S.j.continuous (S.dense_dom a)).mono (by rintro _ ⟨u, hu, rfl⟩; exact hu)

theorem adjoint_op : (S.op a).adjoint = S.op a.adj := by
  have hd := S.dense_op a
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) (LinearPMap.IsFormalAdjoint.le_adjoint hd ?_)
  · rintro ⟨x, y⟩ hxy
    obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hxy
    set y := (S.op a).adjoint x
    have hx : (x : H) = S.res a.adj 1 (y + x) := by
      refine ext_inner_left ℂ fun f => ?_
      obtain ⟨u, hu, hLu⟩ := (LinearPMap.mem_graph_iff _).1 (S.res_mem_graph a one_pos f)
      have h := LinearPMap.adjoint_isFormalAdjoint hd x u
      rw [← S.adjoint_res a one_pos, ContinuousLinearMap.adjoint_inner_right, inner_add_right]
      dsimp only at hu hLu
      rw [hLu, hu] at h
      have h' := congrArg (starRingEnd ℂ) h
      rw [inner_conj_symm, inner_conj_symm] at h'
      rw [h']
      simp [inner_sub_left]
    have h := S.res_mem_graph a.adj one_pos (y + x)
    rw [← hx] at h
    simpa using h
  · intro x y
    obtain ⟨u, hu, h⟩ := (S.mem_graph_op_iff a).1 ((S.op a).mem_graph x)
    obtain ⟨w, hw, h'⟩ := (S.mem_graph_op_iff a.adj).1 ((S.op a.adj).mem_graph y)
    rw [← hw, ← h w, ← hu, ← inner_conj_symm (S.j u), ← h' u, inner_conj_symm]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- Telescoping over dyadic scales. -/
theorem tsum_telescope {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {c : E'}
    (b : ℤ → ℝ) (f : ℤ → E) (_ : ℝ) (h0 : ∀ k, 0 ≤ b k) (h1 : ∀ k, b k ≤ ‖c‖ ^ 2)
    (h : ∀ k, 3 / 4 * ‖f (k + 1)‖ ^ 2 ≤ b k - b (k + 1)) :
    ∑' k, ‖f k‖ₑ ^ 2 ≤ 4 * ‖c‖ₑ ^ 2 := by
  have key (z : ℤ) (m : ℕ) :
      ∑ i ∈ Finset.range m, ‖f (z + 1 + i)‖ ^ 2 ≤ 4 / 3 * (b z - b (z + m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 := h (z + m)
      have e : z + 1 + (m : ℤ) = z + m + 1 := by ring
      have e' : z + ((m + 1 : ℕ) : ℤ) = z + m + 1 := by push_cast; ring
      rw [e, e']
      linarith
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k.natAbs ≤ N :=
    ⟨s.sup Int.natAbs, fun k hk => Finset.le_sup (f := Int.natAbs) hk⟩
  have hsub : s ⊆ (Finset.range (2 * N + 1)).image fun i : ℕ => (-N - 1 : ℤ) + 1 + i := by
    intro k hk
    have := hN k hk
    exact Finset.mem_image.2 ⟨(k + N).toNat, Finset.mem_range.2 (by omega), by omega⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_image fun a _ b _ hab => by simpa using hab]
  have e (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e' : ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, e', e4,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((key _ _).trans ?_)
  have := h0 (-N - 1 + (2 * N + 1 : ℕ))
  have := h1 (-N - 1)
  have := sq_nonneg ‖c‖
  linarith

omit [CompleteSpace H] in
theorem re_self (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

omit [CompleteSpace H] in
theorem re_symm (x y : H) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  simpa using inner_re_symm (𝕜 := ℂ) x y

/-- Real part of (W) for the Laplacian. -/
theorem lap_re {t : ℝ} (ht : 0 < t) (h : H) (v : V) :
    (⟪S.j (S.resV (Coeff.one K) t h), S.j v⟫_ℂ).re +
      t ^ 2 * (⟪S.D (S.resV (Coeff.one K) t h), S.D v⟫_ℂ).re = (⟪h, S.j v⟫_ℂ).re := by
  have := congrArg Complex.re (S.isWeakSol_resV (Coeff.one K) ht h v)
  rwa [inner_zero_left, mul_zero, add_zero, ← Complex.ofReal_pow, Complex.add_re,
    Complex.re_ofReal_mul] at this

theorem lap_step {s : ℝ} (hs : 0 < s) (h : H) :
    3 / 4 * ‖((2 * s : ℝ) : ℂ) • S.D (S.resV (Coeff.one K) (2 * s) h)‖ ^ 2 ≤
      (⟪S.res (Coeff.one K) s h, h⟫_ℂ).re - (⟪S.res (Coeff.one K) (2 * s) h, h⟫_ℂ).re := by
  have h2s : 0 < 2 * s := by positivity
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h2s.le, mul_pow]
  change _ ≤ (⟪S.j (S.resV (Coeff.one K) s h), h⟫_ℂ).re -
    (⟪S.j (S.resV (Coeff.one K) (2 * s) h), h⟫_ℂ).re
  have hx := S.lap_re hs h
  have hz := S.lap_re h2s h
  set x := S.resV (Coeff.one K) s h
  set z := S.resV (Coeff.one K) (2 * s) h
  have h1 := hx z
  have h2 := hz x
  have h3 := hx (x - z)
  have h4 := hz (x - z)
  have h5 := re_self (S.j (x - z))
  have h6 := re_self (S.D (x - z))
  simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re] at h3 h4 h5 h6
  rw [re_symm (S.j x) h, re_symm (S.j z) h]
  have h7 := re_self (S.D z)
  have h8 := re_symm (S.D z) (S.D x)
  have h9 := re_symm (S.j z) (S.j x)
  rw [h8] at h2 h4 h6
  have h10 := sq_nonneg ‖S.j x - S.j z‖
  have h11 := mul_nonneg (sq_nonneg s) (sq_nonneg ‖S.D x - S.D z‖)
  rw [← h6] at h11
  rw [← h5] at h10
  rw [← h7]
  linarith

theorem lap_bdd {s : ℝ} (hs : 0 < s) (x : V) :
    0 ≤ (⟪S.D (S.resV (Coeff.one K) s (S.j x)), S.D x⟫_ℂ).re ∧
      (⟪S.D (S.resV (Coeff.one K) s (S.j x)), S.D x⟫_ℂ).re ≤ ‖S.D x‖ ^ 2 := by
  have hp := S.lap_re hs (S.j x)
  set p := S.resV (Coeff.one K) s (S.j x)
  have h1 := hp (x - p)
  have h2 := re_self (S.j (x - p))
  simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re] at h1 h2
  have h3 := sq_nonneg ‖S.j x - S.j p‖
  rw [← h2] at h3
  have h4 : 0 ≤ (⟪S.D p, S.D x⟫_ℂ).re - (⟪S.D p, S.D p⟫_ℂ).re :=
    nonneg_of_mul_nonneg_right (a := s ^ 2) (by linarith) (by positivity)
  rw [re_self] at h4
  have h5 : (⟪S.D p, S.D x⟫_ℂ).re ≤ ‖S.D p‖ * ‖S.D x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  constructor
  · linarith [sq_nonneg ‖S.D p‖]
  · nlinarith [sq_nonneg (‖S.D p‖ - ‖S.D x‖)]

theorem lap_step' {s : ℝ} (hs : 0 < s) (x : V) :
    3 / 4 * ‖(((2 * s)⁻¹ : ℝ) : ℂ) • (S.j x - S.res (Coeff.one K) (2 * s) (S.j x))‖ ^ 2 ≤
      (⟪S.D (S.resV (Coeff.one K) s (S.j x)), S.D x⟫_ℂ).re -
        (⟪S.D (S.resV (Coeff.one K) (2 * s) (S.j x)), S.D x⟫_ℂ).re := by
  have h2s : 0 < 2 * s := by positivity
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  change 3 / 4 * (_ * ‖S.j x - S.j (S.resV (Coeff.one K) (2 * s) (S.j x))‖ ^ 2) ≤ _
  have hp := S.lap_re hs (S.j x)
  have hz := S.lap_re h2s (S.j x)
  set p := S.resV (Coeff.one K) s (S.j x)
  set z := S.resV (Coeff.one K) (2 * s) (S.j x)
  -- the equation for `d = p - z`, with `e = x - z`
  have hd (v : V) : (⟪S.j (p - z), S.j v⟫_ℂ).re + s ^ 2 * (⟪S.D (p - z), S.D v⟫_ℂ).re =
      3 / 4 * (⟪S.j (x - z), S.j v⟫_ℂ).re := by
    have h1 := hp v
    have h2 := hz v
    simp only [map_sub, inner_sub_left, Complex.sub_re]
    linarith
  have h1 := hd x
  have h2 := hd (x - z)
  have h3 := hd (p - z)
  have h4 := hz (p - z)
  rw [re_self, re_self] at h3
  have h5 : (⟪S.j (x - z), S.j (p - z)⟫_ℂ).re ≤ ‖S.j (x - z)‖ * ‖S.j (p - z)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h6 : ‖S.j (p - z)‖ ≤ 3 / 4 * ‖S.j (x - z)‖ := by
    have := mul_nonneg (sq_nonneg s) (sq_nonneg ‖S.D (p - z)‖)
    by_contra hc
    nlinarith [norm_nonneg (S.j (x - z)), norm_nonneg (S.j (p - z))]
  have h7 : (⟪S.j (x - z), S.j (p - z)⟫_ℂ).re ≤ 3 / 4 * ‖S.j (x - z)‖ ^ 2 := by
    nlinarith [norm_nonneg (S.j (x - z))]
  have h8 := re_symm (S.D z) (S.D (p - z))
  have h9 := re_symm (S.j (x - z)) (S.j (p - z))
  have h10 := re_self (S.j (x - z))
  have h11 : (⟪S.D (p - z), S.D (x - z)⟫_ℂ).re =
      (⟪S.D (p - z), S.D x⟫_ℂ).re - (⟪S.D (p - z), S.D z⟫_ℂ).re := by
    rw [map_sub S.D x z, inner_sub_right, Complex.sub_re]
  have h12 : (⟪S.j (x - z), S.j (p - z)⟫_ℂ).re =
      (⟪S.j x, S.j (p - z)⟫_ℂ).re - (⟪S.j z, S.j (p - z)⟫_ℂ).re := by
    rw [map_sub S.j x z, inner_sub_left, Complex.sub_re]
  have h13 : (⟪S.D (p - z), S.D x⟫_ℂ).re = (⟪S.D p, S.D x⟫_ℂ).re - (⟪S.D z, S.D x⟫_ℂ).re := by
    rw [map_sub, inner_sub_left, Complex.sub_re]
  rw [← h13, ← map_sub]
  have h14 : 3 / 16 * ‖S.j (x - z)‖ ^ 2 ≤ s ^ 2 * (⟪S.D (p - z), S.D x⟫_ℂ).re := by
    rw [h10] at h2
    rw [h11] at h2
    nlinarith
  have h15 : 3 / 4 * ((2 * s)⁻¹ ^ 2 * ‖S.j (x - z)‖ ^ 2) =
      (3 / 16 * ‖S.j (x - z)‖ ^ 2) / s ^ 2 := by field_simp; ring
  rw [h15, div_le_iff₀ (by positivity)]
  linarith

/-- 4a: telescoping square function for the Laplacian. -/
theorem lap_sq_grad (h : H) :
    ∑' k : ℤ, ‖(((2 : ℝ) ^ k : ℝ) : ℂ) • S.D (S.resV (Coeff.one K) (2 ^ k) h)‖ₑ ^ 2 ≤
      4 * ‖h‖ₑ ^ 2 := by
  refine tsum_telescope (fun k => (⟪S.res (Coeff.one K) (2 ^ k) h, h⟫_ℂ).re)
    (fun k => _) 0 (fun k => ?_) (fun k => ?_) fun k => ?_
  · have := (S.isWeakSol_resV (Coeff.one K) (t := 2 ^ k) (by positivity) h).re_nonneg
    rwa [← inner_conj_symm, Complex.conj_re]
  · refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    gcongr
    exact S.norm_res_le _ (by positivity) h
  · have hs : (0 : ℝ) < 2 ^ k := by positivity
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
    rw [h2]
    exact S.lap_step hs h

/-- 4b. -/
theorem lap_sq_sub (x : V) :
    ∑' k : ℤ, ‖(((2 : ℝ) ^ (-k) : ℝ) : ℂ) • (S.j x - S.res (Coeff.one K) (2 ^ k) (S.j x))‖ₑ ^ 2 ≤
      4 * ‖S.D x‖ₑ ^ 2 := by
  refine tsum_telescope (fun k => (⟪S.D (S.resV (Coeff.one K) (2 ^ k) (S.j x)), S.D x⟫_ℂ).re)
    (fun k => _) 0 (fun k => (S.lap_bdd (by positivity) x).1)
    (fun k => (S.lap_bdd (by positivity) x).2) fun k => ?_
  have hs : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  rw [zpow_neg, h2]
  exact S.lap_step' hs x

end FormSys
end Kato
