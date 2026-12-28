module

public import Joined.WindowHomogeneous.LinearNorm
public import Joined.WindowHomogeneous.SquareBounds

@[expose] public section

/-! `∫E[X(L,A)e(A_s)]ds = E[eW(X-(L/l)κV)]+O(√τ‖X‖)` for `X = a_L+G_L(A)`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

/-- `a_n+G_n(U)`. -/
def affine (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ) (n : ℕ) (U : Finset (Fin N)) : ℝ :=
  a n+∑ i ∈ U, g n i

/-- `(n/l)κ_n`. -/
noncomputable def drift (d : ℕ) (v : Fin N → ℝ) (g : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  n/rowRate d*slope d v (g n)

theorem cnt_mono_set {F G : ℕ → Finset (Fin N) → ℝ}
    (h : ∀ n : ℕ, (n:ℝ)/rowRate d ≤ 2 → setMean d m (F n) ≤ setMean d m (G n)) :
    cntMean d m F ≤ cntMean d m G := by
  have hl := rowRate_pos (d := d)
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n ?_)
    (reset_count_mass_nonneg _ hl.le n)
  have h₁ : (n.val:ℝ) ≤ ⌊rowRate d+rowRate d⌋₊ := by
    exact_mod_cast Nat.le_of_lt_succ n.isLt
  have h₂ := Nat.floor_le (by linarith : 0 ≤ rowRate d+rowRate d)
  rw [div_le_iff₀ hl]; linarith

theorem energy_le (h : RowScores d m N v τ) (a : ℕ → ℝ) {g : ℕ → Fin N → ℝ}
    (hg : ∀ n, ∑ x, g n x = 0) :
    ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      (d*(∑ x, (g n x)^2)/((N:ℝ)-1)) ≤ 2*cntMean d m fun n U => (affine a g n U)^2 := by
  rw [← cntMean_mul]
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_
    (reset_count_mass_nonneg _ rowRate_pos.le n)
  rw [setMean_mul]
  have h₁ := (linear_square h (hg n)).2
  have h₂ := affine_square h (a n) (hg n)
  unfold affine; rw [h₂]; linarith [sq_nonneg (a n)]

/-- The integrand after 12.4(a). -/
theorem linear_test (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1) (a : ℕ → ℝ)
    {g : ℕ → Fin N → ℝ} (hg : ∀ n, ∑ x, g n x = 0) (e : Finset (Fin N) → ℝ) :
    |testMean d m v s (affine a g) e-
      (finalMean d m v s (fun n p => e (referencePool p)*affine a g n (referencePool p))+
        s*finalMean d m v s (fun n p => e (referencePool p)*drift d v g n))| ≤
      16*Real.sqrt τ*Real.sqrt (cntMean d m fun n U => (affine a g n U)^2)*
        ((1+|s|)*Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2)) := by
  have ho := h.path hs
  have hτ := h.pos
  let D : PathFn d m N := fun n p p' =>
    arrScore (g n) p-arrScore (g n) p'-s*(n/rowRate d)*slope d v (g n)
  have e₁ : testMean d m v s (affine a g) e-
      (finalMean d m v s (fun n p => e (referencePool p)*affine a g n (referencePool p))+
        s*finalMean d m v s (fun n p => e (referencePool p)*drift d v g n)) =
      pathMean d m v s fun n p p' => e (referencePool p')*D n p p' := by
    rw [← pathMean_final,← pathMean_final,← pathMean_mul,← pathMean_add]
    unfold testMean
    rw [← pathMean_sub]
    congr 1; funext n p p'
    simp only [D,affine,drift,arrScore]; ring
  rw [e₁]
  have h₁ := pathMean_cauchy ho (fun _ _ p' => e (referencePool p')) D
  have e₂ : pathMean d m v s (fun n p p' => (e (referencePool p'))^2) =
      rowMean d m v (rowRate d) s fun U => (e U)^2 := by
    rw [← finalMean_pool,← pathMean_final]
  rw [e₂] at h₁
  refine h₁.trans ?_
  rw [mul_comm (16*Real.sqrt τ*_),mul_assoc,mul_comm (1+|s|),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h₂ := linear_translate h hs g hg
  have h₃ := energy_le h a hg
  have h₄ : 0 ≤ cntMean d m fun n U => (affine a g n U)^2 := cntMean_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h₂.trans ?_⟩
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hτ.le,Real.sq_sqrt h₄]
  have := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 128*τ*(1+|s|)^2)
  linarith

theorem drift_square (h : RowScores d m N v τ) (a : ℕ → ℝ) {g : ℕ → Fin N → ℝ}
    (hg : ∀ n, ∑ x, g n x = 0) {n : ℕ} (hn : (n:ℝ)/rowRate d ≤ 2) :
    (drift d v g n)^2 ≤ 8*setMean d m fun U => (affine a g n U)^2 := by
  have h₀ : 0 ≤ (n:ℝ)/rowRate d := div_nonneg (Nat.cast_nonneg _) rowRate_pos.le
  have h₁ := (linear_square h (hg n)).2
  have h₂ := affine_square h (a n) (hg n)
  have h₃ := slope_square h (g n)
  unfold affine; rw [h₂]
  unfold drift; rw [mul_pow]
  have h₄ : ((n:ℝ)/rowRate d)^2 ≤ 4 := by nlinarith
  have := mul_le_mul h₄ (h₃.trans h₁) (sq_nonneg _) (by norm_num)
  nlinarith [sq_nonneg (a n)]

/-- `Y_n = X_n-(n/l)κ_nV`. -/
noncomputable def tiltedLinear (d : ℕ) (v : Fin N → ℝ) (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ) (n : ℕ)
    (U : Finset (Fin N)) : ℝ := affine a (fun n x => g n x-drift d v g n*v x) n U

theorem tilted_eq (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ) (n : ℕ) (U : Finset (Fin N)) :
    tiltedLinear d v a g n U = affine a g n U-drift d v g n*∑ i ∈ U, v i := by
  unfold tiltedLinear affine; rw [sum_sub_distrib,← mul_sum]; ring

theorem tilted_square (h : RowScores d m N v τ) (a : ℕ → ℝ) {g : ℕ → Fin N → ℝ}
    (hg : ∀ n, ∑ x, g n x = 0) :
    cntMean d m (fun n U => (tiltedLinear d v a g n U)^2) ≤
      18*cntMean d m fun n U => (affine a g n U)^2 := by
  rw [← cntMean_mul]
  refine cnt_mono_set fun n hn => ?_
  rw [setMean_mul]
  exact shifted_square h (a n) _ (by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) rowRate_pos.le)]; exact hn) (hg n)

/-- The main term `∫E[X e(A_s)]ds = E[eWY]+O(√τ‖X‖)`. -/
theorem linear_integral {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ e : Finset (Fin N) → ℝ, (∀ U, |e U| ≤ 1) → (∀ U, 1 < |∑ i ∈ U, v i| → e U = 0) →
      ∀ (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ), (∀ n, ∑ x, g n x = 0) →
      |(∫ s in (-winR R₀ τ)..winR R₀ τ, testMean d m v s (affine a g) e)-
          cntMean d m (fun n U => e U*rowMass d N (∑ i ∈ U, v i)*tiltedLinear d v a g n U)| ≤
        C*Real.sqrt τ*Real.sqrt (cntMean d m fun n U => (affine a g n U)^2) := by
  obtain ⟨C₁,hC₁,k₁⟩ := root_decay R₀
  obtain ⟨C₂,hC₂,k₂⟩ := count_integral (R₀ := R₀) (by linarith)
  obtain ⟨t,ht,k₃⟩ := setup_winR hR₀
  set K := ∫ s : ℝ, Real.exp (-(1/32)*s^2) with hK
  have hK₀ : 0 ≤ K := integral_nonneg fun s => (Real.exp_pos _).le
  refine ⟨16*(C₁*K)+4*C₂,by nlinarith [mul_nonneg (by linarith : 0 ≤ C₁) hK₀],?_⟩
  filter_upwards [k₁,k₂,Ioo_mem_nhdsGT ht,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with τ h₁ h₂ hτ hτ₁ d m N _ v h e he hs a g hg
  have S := k₃ τ hτ.1 hτ.2 h
  have := h.nonempty
  have hτ₀ := h.pos
  have hR : 0 ≤ winR R₀ τ := by linarith [S.large]
  have h₁' := fun s hs₁ => h₁ h s hs₁ e he hs
  let F₁ : ℕ → Finset (Fin N) → ℝ := fun n U => e U*affine a g n U
  let F₂ : ℕ → Finset (Fin N) → ℝ := fun n U => e U*drift d v g n
  have b₁ := h₂ h F₁ (fun n U hU => by simp only [F₁]; rw [hs U hU,zero_mul]) (fun _ => 1)
    continuous_const (fun s => by rw [abs_one]; linarith [abs_nonneg s])
  have b₂ := h₂ h F₂ (fun n U hU => by simp only [F₂]; rw [hs U hU,zero_mul]) (fun s => s)
    continuous_id (fun s => by linarith [abs_nonneg s])
  clear h₁ h₂ k₁ k₂ k₃
  generalize winR R₀ τ = R at *
  set A := Real.sqrt (cntMean d m fun n U => (affine a g n U)^2) with hA
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have hσ : 0 < (rowSigma d N)^2 := by
    obtain ⟨-,-,-,r₄⟩ := rowSigma_facts h; linarith
  have w₁ (U : Finset (Fin N)) : ∫ s, 1*rowTilt d v s U = rowMass d N (∑ i ∈ U, v i) := by
    simp only [one_mul]; exact integral_tilt hσ _
  have w₂ (U : Finset (Fin N)) : ∫ s, s*rowTilt d v s U =
      -((∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) := by
    have := integral_two_mul_tilt hσ (∑ i ∈ U, v i)
    have e₁ : (fun s => 2*s*tilt ((rowSigma d N)^2) (∑ i ∈ U, v i) s) =
        fun s => 2*(s*rowTilt d v s U) := by funext s; unfold rowTilt; ring
    rw [e₁,integral_const_mul] at this
    unfold rowMass; linarith
  simp only [w₁,w₂] at b₁ b₂
  have q₁ : Real.sqrt (cntMean d m fun n U => (F₁ n U)^2) ≤ A :=
    Real.sqrt_le_sqrt (cntMean_mono fun n U => by
      simp only [F₁]; rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (he U))
  have q₂ : Real.sqrt (cntMean d m fun n U => (F₂ n U)^2) ≤ 3*A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,hA,Real.sq_sqrt (cntMean_nonneg fun _ _ => sq_nonneg _)]
    refine le_trans (cnt_mono_set (G := fun n U => 8*(affine a g n U)^2) fun n hn => ?_) ?_
    · rw [setMean_mul]
      refine le_trans ?_ (drift_square h a hg hn)
      refine (setMean_mono fun U => ?_).trans_eq (setMean_const _)
      simp only [F₂]; rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (he U)
    · rw [cntMean_mul]
      have : 0 ≤ cntMean d m fun n U => (affine a g n U)^2 := cntMean_nonneg fun _ _ => sq_nonneg _
      linarith
  have e₀ : cntMean d m (fun n U => e U*rowMass d N (∑ i ∈ U, v i)*tiltedLinear d v a g n U) =
      cntMean d m (fun n U => F₁ n U*rowMass d N (∑ i ∈ U, v i))+
        cntMean d m (fun n U => F₂ n U*-((∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i))) := by
    rw [← cntMean_add]; congr 1; funext n U
    rw [tilted_eq]; simp only [F₁,F₂]; ring
  have c₁ := finalMean_continuous (d := d) (m := m) v fun n q => F₁ n (referencePool q)
  have c₂ := finalMean_continuous (d := d) (m := m) v fun n q => F₂ n (referencePool q)
  have ct : Continuous fun s => testMean d m v s (affine a g) e := pathMean_continuous v _
  have cr : Continuous fun s => -(1*finalMean d m v s (fun n q => F₁ n (referencePool q))+
      s*finalMean d m v s (fun n q => F₂ n (referencePool q))) :=
    ((continuous_const.mul c₁).add (continuous_id.mul c₂)).neg
  have b₃ := path_error (g := fun s => testMean d m v s (affine a g) e)
    (r := fun s => -(1*finalMean d m v s (fun n q => F₁ n (referencePool q))+
      s*finalMean d m v s (fun n q => F₂ n (referencePool q))))
    (q := fun s => Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2))
    ct cr hR (by positivity : 0 ≤ 16*Real.sqrt τ*A) (by linarith : 0 ≤ C₁)
    (root_nonneg (d := d) (m := m) e) (fun s hs₁ => by
      have := linear_test h (S.ok hs₁) a hg e
      rw [one_mul,← sub_eq_add_neg]; exact this) h₁'
  have e₁ : ∫ s in (-R)..R, -(1*finalMean d m v s (fun n q => F₁ n (referencePool q))+
      s*finalMean d m v s (fun n q => F₂ n (referencePool q))) =
      -((∫ s in (-R)..R, 1*finalMean d m v s (fun n q => F₁ n (referencePool q)))+
        ∫ s in (-R)..R, s*finalMean d m v s (fun n q => F₂ n (referencePool q))) := by
    rw [intervalIntegral.integral_neg]
    exact congrArg Neg.neg (intervalIntegral.integral_add
      ((continuous_const.mul c₁).intervalIntegrable _ _)
      ((continuous_id.mul c₂).intervalIntegrable _ _))
  rw [e₁,← hK] at b₃
  have hρ₁ : root d m e ≤ 1 := by
    unfold root
    refine Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr ?_)
    refine (setMean_mono fun U => ?_).trans_eq (setMean_const (1:ℝ))
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (he U)
  have hτs : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by nlinarith [hτ₁.2])
  rw [e₀]
  have b₄ : 16*Real.sqrt τ*A*(C₁*K*root d m e) ≤ 16*Real.sqrt τ*A*(C₁*K*1) := by gcongr
  have b₅ : C₂*τ*Real.sqrt (cntMean d m fun n U => (F₁ n U)^2) ≤ C₂*Real.sqrt τ*A := by gcongr
  have b₆ : C₂*τ*Real.sqrt (cntMean d m fun n U => (F₂ n U)^2) ≤ C₂*Real.sqrt τ*(3*A) := by
    gcongr
  have t₁ := abs_le.mp (b₃.trans b₄)
  have t₂ := abs_le.mp (b₁.trans b₅)
  have t₃ := abs_le.mp (b₂.trans b₆)
  rw [abs_le]; constructor <;> linarith

end WindowHomogeneous
