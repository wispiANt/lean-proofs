module

public import Joined.WindowHomogeneous.GaussianWeight
public import Joined.WindowHomogeneous.SliceValue
public import Joined.WindowMerge.PoolRelativeWindow

@[expose] public section

/-! 12.2 for the row law: `E_sF = E[F·B_s]` up to `O(τ)‖F‖₂` for `F` supported on `|V| ≤ 1`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d]

/-- The uniform mean of a function of the row. -/
noncomputable def setMean (d m : ℕ) (F : Finset (Fin N) → ℝ) : ℝ :=
  arrMean fun p : RowPos d m ≃ Fin N => F (referencePool p)

theorem setMean_score (v : Fin N → ℝ) (φ : ℝ → ℝ) :
    setMean d m (fun U => φ (∑ i ∈ U, v i)) = uniMean d m v φ := by
  rw [uniMean_eq]; unfold setMean; simp only [score_eq]

theorem setMean_add (F G : Finset (Fin N) → ℝ) :
    setMean d m (fun U => F U+G U) = setMean d m F+setMean d m G := arrMean_add _ _

theorem setMean_mul (c : ℝ) (F : Finset (Fin N) → ℝ) :
    setMean d m (fun U => c*F U) = c*setMean d m F := arrMean_mul _ _

theorem setMean_sub (F G : Finset (Fin N) → ℝ) :
    setMean d m (fun U => F U-G U) = setMean d m F-setMean d m G := by
  have h := setMean_add (d := d) (m := m) F (fun U => -1*G U)
  rw [setMean_mul] at h
  have h₂ : (fun U => F U-G U) = fun U => F U+-1*G U := by funext U; ring
  rw [h₂,h]; ring

theorem setMean_mono {F G : Finset (Fin N) → ℝ} (h : ∀ U, F U ≤ G U) :
    setMean d m F ≤ setMean d m G := arrMean_mono fun _ => h _

theorem setMean_nonneg {F : Finset (Fin N) → ℝ} (h : ∀ U, 0 ≤ F U) : 0 ≤ setMean d m F :=
  arrMean_nonneg fun _ => h _

theorem setMean_abs {F G : Finset (Fin N) → ℝ} (h : ∀ U, |F U| ≤ G U) :
    |setMean d m F| ≤ setMean d m G := abs_arrMean_le.trans (setMean_mono h)

theorem setMean_const [Nonempty (RowPos d m ≃ Fin N)] (c : ℝ) :
    setMean d m (fun _ : Finset (Fin N) => c) = c := arrMean_const c

theorem setMean_zero [Nonempty (RowPos d m ≃ Fin N)] (v : Fin N → ℝ) (F : Finset (Fin N) → ℝ) :
    rowMean d m v (rowRate d) 0 F = setMean d m F := by
  rw [rowMean_repr v _ 0 rowRate_floor.le]
  have h (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) : (arrMean fun p : RowPos d m ≃ Fin N =>
      pairWeight v (slotL d m) (slotR d m) (-0*d/rowRate d) n p*F (referencePool p)) =
      setMean d m F := by unfold pairWeight setMean; simp
  simp only [h]
  rw [← sum_mul,reset_count_mass_sum,one_mul]

/-- `|E[FG]| ≤ ‖F‖₂‖G‖₂`. -/
theorem setMean_cauchy (F G : Finset (Fin N) → ℝ) : |setMean d m (fun U => F U*G U)| ≤
    Real.sqrt (setMean d m fun U => (F U)^2)*Real.sqrt (setMean d m fun U => (G U)^2) := by
  rw [← Real.sqrt_mul (setMean_nonneg fun U => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  unfold setMean arrMean
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- The likelihood ratio of `E_s` on rows. -/
theorem exists_ratio (v : Fin N → ℝ) (s : ℝ) :
    ∃ A : Finset (Fin N) → ℝ, (∀ F : Finset (Fin N) → ℝ,
      rowMean d m v (rowRate d) s F = setMean d m fun U => F U*A U) ∧
    ∀ (W : Finset (Fin N) → ℝ), (setMean d m fun U => |A U/W U-1|^2) =
      let w : ℝ := 1/Fintype.card (RowPos d m ≃ Fin N)
      let mass (U : Finset (Fin N)) := ∑ p : RowPos d m ≃ Fin N,
        if referencePool p = U then w else 0
      let num (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) (U : Finset (Fin N)) :=
        ∑ p : RowPos d m ≃ Fin N, if referencePool p = U then
          w*∏ i ∈ range n.val, (1+-s*d/rowRate d*poolSlot v i p) else 0
      ∑ U, mass U*|((∑ n, resetCountMass (rowRate d) n*num n U)/mass U)/W U-1|^2 := by
  let P := RowPos d m ≃ Fin N
  let w : ℝ := 1/Fintype.card P
  let mass (U : Finset (Fin N)) := ∑ p : P, if referencePool p = U then w else 0
  let num (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) (U : Finset (Fin N)) :=
    ∑ p : P, if referencePool p = U then
      w*∏ i ∈ range n.val, (1+-s*d/rowRate d*poolSlot v i p) else 0
  let A := fun U => (∑ n, resetCountMass (rowRate d) n*num n U)/mass U
  have hw : 0 ≤ w := by positivity
  have hm (F : Finset (Fin N) → ℝ) : setMean d m F = ∑ U, mass U*F U := by
    unfold setMean arrMean
    simp only [mass,sum_mul]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (referencePool p) (fun U _ h => by rw [ite_eq_right h.symm,zero_mul])
      (by simp)]
    simp [w,P]; ring
  have hz (U : Finset (Fin N)) (h : mass U = 0) (n) : num n U = 0 := by
    have h₁ := (sum_eq_zero_iff_of_nonneg (fun p _ => by split_ifs <;> simp [hw])).mp h
    refine sum_eq_zero fun p hp => ?_
    have := h₁ p hp
    split_ifs with h₂
    · rw [ite_eq_left h₂] at this; rw [this,zero_mul]
    · rfl
  refine ⟨A,fun F => ?_,fun W => hm _⟩
  rw [hm,rowMean]
  rw [← poisson_pool_joint_expectation,Fintype.sum_prod_type]
  have h₁ (U : Finset (Fin N)) : mass U*(F U*A U) =
      ∑ n, resetCountMass (rowRate d) n*(F U*num n U) := by
    by_cases h : mass U = 0
    · simp [h,hz U h]
    · have : mass U*(F U*A U) = F U*∑ n, resetCountMass (rowRate d) n*num n U := by
        simp only [A]; field_simp
      rw [this,mul_sum]
      exact sum_congr rfl fun n _ => by ring
  simp only [h₁]
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum]
  have h₂ : ∑ U, F U*num n U = ∑ p : P,
      w*(F (referencePool p)*∏ i ∈ range n.val, (1+-s*d/rowRate d*poolSlot v i p)) := by
    simp only [num,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (referencePool p) (fun U _ h => by rw [ite_eq_right h.symm,mul_zero])
      (by simp)]
    simp; ring
  refine Eq.trans ?_ (mul_sum _ _ _)
  rw [h₂,← mul_sum]
  simp only [w,P]; ring

/-- The window `R₀√log(1/τ)`. -/
noncomputable def winR (R₀ τ : ℝ) : ℝ := R₀*Real.sqrt (Real.log (1/τ))

/-- `B_s` for the row. -/
noncomputable def rowTilt (d : ℕ) (v : Fin N → ℝ) (s : ℝ) (U : Finset (Fin N)) : ℝ :=
  tilt ((rowSigma d N)^2) (∑ i ∈ U, v i) s

theorem rowTilt_le {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ) (s : ℝ)
    {U : Finset (Fin N)} (hV : |∑ i ∈ U, v i| ≤ 1) :
    rowTilt d v s U ≤ Real.exp (2*|s|-s^2/2) := by
  obtain ⟨r₁,r₂,-,s₄⟩ := rowSigma_facts h
  have hσ₁ : (rowSigma d N)^2 ≤ 1 := pow_le_one₀ (by linarith) r₂
  have hσ₀ : 0 < (rowSigma d N)^2 := by linarith
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_iff₀ hσ₀]
  have h₈ : -(s*∑ i ∈ U, v i) ≤ |s| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hV
  have := abs_nonneg s
  nlinarith [sq_nonneg s]

theorem density_window (R₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ → ∀ s : ℝ,
      |s| ≤ winR R₀ τ → ∀ F : Finset (Fin N) → ℝ, (∀ U, 1 < |∑ i ∈ U, v i| → F U = 0) →
      |rowMean d m v (rowRate d) s F-setMean d m fun U => F U*rowTilt d v s U| ≤
        C*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*Real.sqrt (setMean d m fun U => (F U)^2) := by
  have key := reset_pool_relative_window 1 R₀ (1/10) (by norm_num) (by norm_num) 2 (by norm_num)
  dsimp only at key
  have hC₀' : 1 ≤ 3+|(1:ℝ)|+1/(1/10)+2*((2:ℕ):ℝ)+(2:ℝ)^(2*(2*2)) := by norm_num
  have hD₀' : 0 ≤ 8*((2:ℕ).factorial:ℝ)*Real.exp (7+4*((2:ℕ):ℝ)^2)*(880000:ℝ)^2 := by
    positivity
  generalize 3+|(1:ℝ)|+1/(1/10)+2*((2:ℕ):ℝ)+(2:ℝ)^(2*(2*2)) = C₀ at key hC₀'
  generalize 8*((2:ℕ).factorial:ℝ)*Real.exp (7+4*((2:ℕ):ℝ)^2)*(880000:ℝ)^2 = D₀ at key hD₀'
  refine ⟨(1+Real.sqrt D₀)*C₀^14,?_,?_⟩
  · have := one_le_pow₀ (n := 14) hC₀'
    nlinarith [Real.sqrt_nonneg D₀]
  filter_upwards [key,self_mem_nhdsWithin] with τ hk hτ
  intro d m N _ v h s hs F hF
  have hτ₀ : 0 < τ := hτ
  have := h.nonempty
  have hc := h.card; have hl := h.large
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hfl := rowRate_floor (d := d)
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨-,-,s₃,s₄⟩ := rowSigma_facts h
  have h₁ := (hk (K := d) (I := Fin 0) (O := Fin m) v (rowRate d) s 1 d
    (by unfold rowRate; ring) le_rfl le_rfl hs (by omega) hd hfl.le (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp) h.sum h.norm h.bd
    (by simp; exact_mod_cast (by omega : 5*d ≤ 3*N))).1
  obtain ⟨A,hA,hA₂⟩ := exists_ratio (d := d) (m := m) v s
  have hσ : ((d+Fintype.card (Fin 0) : ℕ):ℝ)*(N-((d+Fintype.card (Fin 0) : ℕ):ℝ))/(N*d) =
      (rowSigma d N)^2 := by rw [s₃]; simp; field_simp
  rw [hσ] at h₁
  have h₂ := hA₂ (rowTilt d v s)
  have h₃ : (setMean d m fun U => |A U/rowTilt d v s U-1|^2) ≤
      D₀*((C₀*(1+|s|))^14*τ)^2 := by rw [h₂]; exact h₁
  have ht (U : Finset (Fin N)) : 0 < rowTilt d v s U := Real.exp_pos _
  have h₄ : rowMean d m v (rowRate d) s F-setMean d m (fun U => F U*rowTilt d v s U) =
      setMean d m fun U => (F U*rowTilt d v s U)*(A U/rowTilt d v s U-1) := by
    rw [hA,← setMean_sub]; congr 1; funext U
    have := (ht U).ne'; field_simp
  rw [h₄]
  refine (setMean_cauchy _ _).trans ?_
  have h₅ : Real.sqrt (setMean d m fun U => (A U/rowTilt d v s U-1)^2) ≤
      Real.sqrt D₀*((C₀*(1+|s|))^14*τ) := by
    simp only [sq_abs] at h₃
    refine (Real.sqrt_le_sqrt h₃).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hD₀',Real.sqrt_sq (by positivity)]
  have h₆ : Real.sqrt (setMean d m fun U => (F U*rowTilt d v s U)^2) ≤
      Real.exp (2*|s|-s^2/2)*Real.sqrt (setMean d m fun U => (F U)^2) := by
    have h₇ : (setMean d m fun U => (F U*rowTilt d v s U)^2) ≤
        (Real.exp (2*|s|-s^2/2))^2*setMean d m fun U => (F U)^2 := by
      rw [← setMean_mul]
      refine setMean_mono fun U => ?_
      by_cases hV : 1 < |∑ i ∈ U, v i|
      · rw [hF U hV]; simp
      · rw [mul_pow,mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht U).le
          (rowTilt_le h s (not_lt.mp hV)) 2) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt h₇).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le]
  refine (mul_le_mul h₆ h₅ (Real.sqrt_nonneg _) (by positivity)).trans ?_
  set S := Real.sqrt (setMean d m fun U => (F U)^2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have : Real.exp (2*|s|-s^2/2)*S*(Real.sqrt D₀*((C₀*(1+|s|))^14*τ)) =
      Real.sqrt D₀*(C₀^14*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*S) := by ring
  rw [this]
  have h₉ : 0 ≤ C₀^14*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*S := by positivity
  linarith

end WindowHomogeneous
