module

/- Telescoping pieces `P_s h - P_{2s} h` for the Laplacian of an abstract form system.
informal-proof.md sections 4 and 5iii. -/
public import Kato.Form

@[expose] public section

open Filter
open scoped InnerProductSpace ENNReal NNReal Topology

noncomputable section

namespace Kato.R3

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (S : FormSys V H K)

/-- `P_t` of the abstract system. -/
abbrev pp (t : ℝ) : H →L[ℂ] V := S.resV (Coeff.one K) t

/-- `g = D* F` weakly. -/
def IsDiv (g : H) (F : K) : Prop := ∀ v, ⟪g, S.j v⟫_ℂ = ⟪F, S.D v⟫_ℂ

variable {S}

theorem pp_weak {t : ℝ} (ht : 0 < t) (f : H) (v : V) :
    ⟪S.j (pp S t f), S.j v⟫_ℂ + (t : ℂ) ^ 2 * ⟪S.D (pp S t f), S.D v⟫_ℂ = ⟪f, S.j v⟫_ℂ := by
  have h := S.isWeakSol_resV (Coeff.one K) ht f v
  rw [inner_zero_left, mul_zero, add_zero] at h
  exact h

theorem norm_pp_le {t : ℝ} (ht : 0 < t) (f : H) : ‖S.j (pp S t f)‖ ≤ ‖f‖ :=
  S.norm_res_le (Coeff.one K) ht f

theorem norm_D_pp_le {t : ℝ} (ht : 0 < t) (f : H) : t * ‖S.D (pp S t f)‖ ≤ ‖f‖ := by
  have h := congrArg Complex.re (pp_weak (S := S) ht f (pp S t f))
  rw [← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul] at h
  have e1 : (⟪S.j (pp S t f), S.j (pp S t f)⟫_ℂ).re = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have e2 : (⟪S.D (pp S t f), S.D (pp S t f)⟫_ℂ).re = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e1, e2] at h
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) f (S.j (pp S t f)))
  have h4 := norm_pp_le (S := S) ht f
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  nlinarith [norm_nonneg f, norm_nonneg (S.j (pp S t f)), sq_nonneg ‖S.j (pp S t f)‖]

theorem pp_symm {t : ℝ} (ht : 0 < t) (f g : H) :
    ⟪S.j (pp S t f), g⟫_ℂ = ⟪f, S.j (pp S t g)⟫_ℂ := by
  rw [← pp_weak ht f (pp S t g), ← inner_conj_symm, ← pp_weak ht g (pp S t f), map_add, map_mul,
    inner_conj_symm, inner_conj_symm, map_pow, Complex.conj_ofReal]

theorem norm_pp_div_le {t : ℝ} (ht : 0 < t) {g : H} {F : K} (h : IsDiv S g F) :
    ‖S.j (pp S t g)‖ ≤ ‖F‖ / t := by
  set y := S.j (pp S t g)
  have h1 : (‖y‖ : ℝ) ^ 2 ≤ ‖F‖ * ‖S.D (pp S t y)‖ := by
    have : ⟪y, y⟫_ℂ = ⟪F, S.D (pp S t y)⟫_ℂ := by rw [← h]; exact pp_symm ht g y
    have e := congrArg norm this
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at e
    rw [e]; exact norm_inner_le_norm _ _
  have h2 := norm_D_pp_le (S := S) ht y
  rw [le_div_iff₀ ht]
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖y‖ * t * ‖y‖ = t * ‖y‖ ^ 2 := by ring
      _ ≤ t * (‖F‖ * ‖S.D (pp S t y)‖) := by gcongr
      _ = ‖F‖ * (t * ‖S.D (pp S t y)‖) := by ring
      _ ≤ ‖F‖ * ‖y‖ := by gcongr

theorem norm_sub_pp_le {t : ℝ} (ht : 0 < t) (y : V) :
    ‖S.j y - S.j (pp S t (S.j y))‖ ≤ t * ‖S.D y‖ := by
  have := (S.norm_res_sub_le (Coeff.one K) ht y).1
  rw [norm_sub_rev]
  refine this.trans_eq ?_
  simp

/-- `P_s h → h` as `s → 0`. -/
theorem tendsto_pp_small (h : H) {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hl : Tendsto s l (𝓝 0)) : Tendsto (fun i => S.j (pp S (s i) h)) l (𝓝 h) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 S.dense h (ε / 4) (by positivity)
  have hlim : Tendsto (fun i => s i * ‖S.D y‖) l (𝓝 0) := by simpa using hl.mul_const ‖S.D y‖
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with i hi
  have h1 := norm_sub_pp_le (S := S) (hs i) y
  have h2 := norm_pp_le (S := S) (hs i) (h - S.j y)
  rw [map_sub, map_sub] at h2
  rw [dist_eq_norm] at hy ⊢
  have e : S.j (pp S (s i) h) - h = (S.j (pp S (s i) h) - S.j (pp S (s i) (S.j y))) -
      (S.j y - S.j (pp S (s i) (S.j y))) - (h - S.j y) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_sub_le _ _) _).trans_lt ?_)
  linarith

/-- The weak range of `D*` is dense if `D` is injective. -/
theorem dense_div (hD : ∀ u : V, S.D u = 0 → u = 0) (h : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ g F, IsDiv S g F ∧ ‖h - g‖ < ε := by
  have h1 (w : H) : IsDiv S (w - S.j (pp S 1 w)) (S.D (pp S 1 w)) := fun v => by
    have := pp_weak (S := S) one_pos w v
    rw [inner_sub_left, ← this]; simp
  let T : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - S.j ∘L pp S 1
  have hT : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz' : ⟪z - S.j (pp S 1 z), z - S.j (pp S 1 z)⟫_ℂ = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 hz (T (z - S.j (pp S 1 z)))
        (LinearMap.mem_range_self _ _)
      change ⟪(z - S.j (pp S 1 z)) - S.j (pp S 1 (z - S.j (pp S 1 z))), z⟫_ℂ = 0 at this
      rw [inner_sub_left, pp_symm one_pos, ← inner_sub_right] at this
      exact this
    have e : z = S.j (pp S 1 z) := sub_eq_zero.1 (inner_self_eq_zero.1 hz')
    have h2 := h1 z (pp S 1 z)
    rw [← e, sub_self, inner_zero_left] at h2
    rw [e, hD _ (inner_self_eq_zero.1 h2.symm), map_zero]
  have hd : Dense (LinearMap.range T.toLinearMap : Set H) := by
    rw [← Submodule.topologicalClosure_eq_top_iff] at hT
    exact (Submodule.dense_iff_topologicalClosure_eq_top).2 hT
  obtain ⟨g, hg, ⟨w, rfl⟩⟩ := Metric.dense_iff.1 hd h ε hε
  refine ⟨_, _, h1 w, ?_⟩
  rw [← dist_eq_norm, dist_comm]; exact hg

/-- `P_s h → 0` as `s → ∞`. -/
theorem tendsto_pp_large (hD : ∀ u : V, S.D u = 0 → u = 0) (h : H) {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hl : Tendsto s l atTop) :
    Tendsto (fun i => S.j (pp S (s i) h)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, F, hg, hy⟩ := dense_div hD h (show 0 < ε / 4 by positivity)
  have hlim : Tendsto (fun i => ‖F‖ / s i) l (𝓝 0) := hl.const_div_atTop _
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with i hi
  have h1 := norm_pp_div_le (hs i) hg
  have h2 := norm_pp_le (S := S) (hs i) (h - g)
  rw [map_sub, map_sub] at h2
  rw [dist_zero_right]
  have := norm_add_le (S.j (pp S (s i) h) - S.j (pp S (s i) g)) (S.j (pp S (s i) g))
  rw [sub_add_cancel] at this
  linarith

/-! ### The pieces -/

variable (S)

/-- `P_s h - P_{2s} h`, `s = 2ʲ`. -/
def pc (h : H) (j : ℤ) : V := pp S (2 ^ j) h - pp S (2 ^ (j + 1)) h

/-- `‖2ʲ D P_{2ʲ} h‖`. -/
def bb (h : H) (j : ℤ) : ℝ := 2 ^ j * ‖S.D (pp S (2 ^ j) h)‖

/-- The forcing of `pc`. -/
def ff (h : H) (j : ℤ) : K :=
  (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ) ^ 2 • S.D (pp S (2 ^ (j + 1)) h) -
    (((2 : ℝ) ^ j : ℝ) : ℂ) ^ 2 • S.D (pp S (2 ^ j) h)

variable {S}

theorem bb_nonneg (h : H) (j : ℤ) : 0 ≤ bb S h j := by unfold bb; positivity

theorem isDiv_pc (h : H) (j : ℤ) : IsDiv S (S.j (pc S h j)) (ff S h j) := fun v => by
  have h1 := pp_weak (S := S) (zpow_pos (two_pos (α := ℝ)) j) h v
  have h2 := pp_weak (S := S) (zpow_pos (two_pos (α := ℝ)) (j + 1)) h v
  rw [pc, ff, map_sub, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
    map_pow, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  linear_combination h1 - h2

theorem norm_ff_le (h : H) (j : ℤ) :
    ‖ff S h j‖ ≤ 2 * 2 ^ j * (bb S h j + bb S h (j + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have e : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h2.le]
  have h0 := bb_nonneg (S := S) h j
  have e1 : ((2 : ℝ) ^ (j + 1)) ^ 2 * ‖S.D (pp S (2 ^ (j + 1)) h)‖ = 2 * 2 ^ j * bb S h (j + 1) := by
    unfold bb; rw [← e]; ring
  have e2 : ((2 : ℝ) ^ j) ^ 2 * ‖S.D (pp S (2 ^ j) h)‖ = 2 ^ j * bb S h j := by
    unfold bb; ring
  rw [e1, e2]
  nlinarith [mul_nonneg h2.le h0]

theorem norm_D_pc_le (h : H) (j : ℤ) :
    2 ^ j * ‖S.D (pc S h j)‖ ≤ bb S h j + bb S h (j + 1) := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have e : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have h1 := norm_sub_le (S.D (pp S (2 ^ j) h)) (S.D (pp S (2 ^ (j + 1)) h))
  rw [← map_sub] at h1
  have h3 : 2 ^ j * ‖S.D (pp S (2 ^ (j + 1)) h)‖ ≤ bb S h (j + 1) := by
    unfold bb; gcongr; · norm_num
    · linarith
  calc _ ≤ 2 ^ j * (‖S.D (pp S (2 ^ j) h)‖ + ‖S.D (pp S (2 ^ (j + 1)) h)‖) := by gcongr; exact h1
    _ ≤ _ := by rw [mul_add]; gcongr; rfl

theorem norm_pc_sq_le (h : H) (j : ℤ) :
    ‖S.j (pc S h j)‖ ^ 2 ≤ 2 * (bb S h j + bb S h (j + 1)) ^ 2 := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have h1 := isDiv_pc (S := S) h j (pc S h j)
  have e := congrArg norm h1
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at e
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have a1 := norm_ff_le (S := S) h j
  have a2 := norm_D_pc_le (S := S) h j
  have a0 := add_nonneg (bb_nonneg (S := S) h j) (bb_nonneg (S := S) h (j + 1))
  calc _ ≤ 2 * 2 ^ j * (bb S h j + bb S h (j + 1)) * ‖S.D (pc S h j)‖ := by gcongr
    _ = 2 * (bb S h j + bb S h (j + 1)) * (2 ^ j * ‖S.D (pc S h j)‖) := by ring
    _ ≤ 2 * (bb S h j + bb S h (j + 1)) * (bb S h j + bb S h (j + 1)) := by gcongr
    _ = _ := by ring

theorem sum_pc (h : H) (N : ℕ) : ∑ j ∈ Finset.Ico (-(N : ℤ)) N, pc S h j =
    pp S (2 ^ (-(N : ℤ))) h - pp S (2 ^ (N : ℤ)) h := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Ico (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, pc, pc]
    · rw [show -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) by push_cast; ring, Nat.cast_succ]
      abel
    · simp
    · simp only [Finset.mem_Ico, Finset.mem_insert]; omega

theorem tendsto_sum_pc (hD : ∀ u : V, S.D u = 0 → u = 0) (h : H) :
    Tendsto (fun N : ℕ => S.j (∑ j ∈ Finset.Ico (-(N : ℤ)) N, pc S h j)) atTop (𝓝 h) := by
  have a1 : Tendsto (fun N : ℕ => (2 : ℝ) ^ (N : ℤ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  have a2 : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) atTop (𝓝 0) := by
    exact a1.inv_tendsto_atTop.congr fun N => (zpow_neg _ _).symm
  have h1 := tendsto_pp_small (S := S) h (fun N : ℕ => zpow_pos (two_pos (α := ℝ)) (-(N : ℤ))) a2
  have h2 := tendsto_pp_large hD h (fun N : ℕ => zpow_pos (two_pos (α := ℝ)) (N : ℤ)) a1
  simpa [sum_pc] using h1.sub h2

theorem tsum_bb (h : H) : ∑' j : ℤ, ENNReal.ofReal (bb S h j) ^ 2 ≤ 4 * ‖h‖ₑ ^ 2 := by
  refine le_trans (le_of_eq (tsum_congr fun j => ?_)) (S.lap_sq_grad h)
  rw [← ofReal_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), bb]

end Kato.R3
