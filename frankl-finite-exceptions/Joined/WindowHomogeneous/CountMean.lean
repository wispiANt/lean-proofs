module

public import Joined.WindowHomogeneous.JointPolynomial
public import Joined.WindowHomogeneous.PathMean
public import Joined.WindowHomogeneous.PoolWindow

@[expose] public section

/-! 12.2 for the row law jointly with the count `L`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d]

/-- `E F(L,U)` at time `0`, where `L` and the row are independent. -/
noncomputable def cntMean (d m : ℕ) (F : ℕ → Finset (Fin N) → ℝ) : ℝ :=
  ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*setMean d m (F n)

omit [NeZero d] in
theorem cnt_path (F : ℕ → Finset (Fin N) → ℝ) : cntMean d m F =
    pathMean d m (fun _ : Fin N => (0:ℝ)) 0 (fun n p _ => F n (referencePool p)) :=
  (pathMean_start _ 0 fun n p => F n (referencePool p)).symm

omit [NeZero d] in
theorem zero_ok : PathOk d N (fun _ : Fin N => (0:ℝ)) 0 0 :=
  ⟨fun _ => by simp,by simp⟩

section
omit [NeZero d]
variable (F G : ℕ → Finset (Fin N) → ℝ)

theorem cntMean_add : cntMean d m (fun n U => F n U+G n U) = cntMean d m F+cntMean d m G := by
  simp only [cnt_path]; exact pathMean_add _ _ _ _

theorem cntMean_sub : cntMean d m (fun n U => F n U-G n U) = cntMean d m F-cntMean d m G := by
  simp only [cnt_path]; exact pathMean_sub _ _ _ _

theorem cntMean_mul (c : ℝ) : cntMean d m (fun n U => c*F n U) = c*cntMean d m F := by
  simp only [cnt_path]; exact pathMean_mul _ _ _ c

variable {F G}

theorem cntMean_mono (h : ∀ n U, F n U ≤ G n U) : cntMean d m F ≤ cntMean d m G := by
  simp only [cnt_path]; exact pathMean_mono zero_ok fun n p _ => h n _

theorem cntMean_nonneg (h : ∀ n U, 0 ≤ F n U) : 0 ≤ cntMean d m F := by
  simp only [cnt_path]; exact pathMean_nonneg zero_ok fun n p _ => h n _

theorem cntMean_abs (h : ∀ n U, |F n U| ≤ G n U) : |cntMean d m F| ≤ cntMean d m G := by
  simp only [cnt_path]; exact pathMean_abs zero_ok fun n p _ => h n _

theorem cntMean_cauchy (F G : ℕ → Finset (Fin N) → ℝ) :
    |cntMean d m (fun n U => F n U*G n U)| ≤
      Real.sqrt (cntMean d m fun n U => (F n U)^2)*
        Real.sqrt (cntMean d m fun n U => (G n U)^2) := by
  simp only [cnt_path]; exact pathMean_cauchy zero_ok _ _

theorem cntMean_one (F : Finset (Fin N) → ℝ) : cntMean d m (fun _ => F) = setMean d m F := by
  unfold cntMean
  rw [← sum_mul,reset_count_mass_sum,one_mul]
end

/-- The likelihood ratio at each count. -/
theorem count_ratio (v : Fin N → ℝ) (s : ℝ) :
    ∃ A : ℕ → Finset (Fin N) → ℝ, (∀ F : ℕ → Finset (Fin N) → ℝ,
      finalMean d m v s (fun n p => F n (referencePool p)) =
        cntMean d m fun n U => F n U*A n U) ∧
    ∀ (W : Finset (Fin N) → ℝ), (cntMean d m fun n U => |A n U/W U-1|^2) =
      let w : ℝ := 1/Fintype.card (RowPos d m ≃ Fin N)
      let mass (U : Finset (Fin N)) := ∑ p : RowPos d m ≃ Fin N,
        if referencePool p = U then w else 0
      let num (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) (U : Finset (Fin N)) :=
        ∑ p : RowPos d m ≃ Fin N, if referencePool p = U then
          w*∏ i ∈ range n.val, (1+-s*d/rowRate d*poolSlot v i p) else 0
      ∑ n, resetCountMass (rowRate d) n*∑ U, mass U*|num n U/mass U/W U-1|^2 := by
  let P := RowPos d m ≃ Fin N
  let w : ℝ := 1/Fintype.card P
  let mass (U : Finset (Fin N)) := ∑ p : P, if referencePool p = U then w else 0
  let num (n : ℕ) (U : Finset (Fin N)) := ∑ p : P, if referencePool p = U then
      w*∏ i ∈ range n, (1+-s*d/rowRate d*poolSlot v i p) else 0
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
  refine ⟨fun n U => num n U/mass U,fun F => ?_,fun W =>
    sum_congr rfl fun n _ => by rw [hm]⟩
  refine sum_congr rfl fun n _ => ?_
  rw [hm]
  congr 1
  have h₁ (U : Finset (Fin N)) : mass U*(F n U*(num n U/mass U)) = F n U*num n U := by
    by_cases h : mass U = 0
    · rw [hz U h]; simp
    · field_simp
  simp only [h₁]
  have h₂ : ∑ U, F n U*num n U = ∑ p : P,
      w*(F n (referencePool p)*∏ i ∈ range n.val, (1+-s*d/rowRate d*poolSlot v i p)) := by
    simp only [num,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (referencePool p) (fun U _ h => by rw [ite_eq_right h.symm,mul_zero])
      (by simp)]
    simp; ring
  rw [h₂]
  unfold arrMean
  rw [sum_div]
  refine sum_congr rfl fun p _ => ?_
  have : ∏ j ∈ range n.val, (1+-s*d/rowRate d*poolSlot v j p) =
      pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n p := prod_congr rfl fun i hi => by
    rw [poolSlot_eq v (by have := mem_range.mp hi; have := count_le n; omega)]
  rw [this]; simp only [w,P]; ring

theorem count_window (R₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ → ∀ s : ℝ,
      |s| ≤ winR R₀ τ → ∀ F : ℕ → Finset (Fin N) → ℝ,
      (∀ n U, 1 < |∑ i ∈ U, v i| → F n U = 0) →
      |finalMean d m v s (fun n p => F n (referencePool p))-
          cntMean d m fun n U => F n U*rowTilt d v s U| ≤
        C*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*Real.sqrt (cntMean d m fun n U => (F n U)^2) := by
  set D₀ := 8*((2:ℕ).factorial:ℝ)*Real.exp (7+4*((2:ℕ):ℝ)^2)*(880000:ℝ)^2 with hD₀
  have hD₀' : 0 ≤ D₀ := by positivity
  refine ⟨(1+Real.sqrt D₀)*30^14,?_,?_⟩
  · nlinarith [Real.sqrt_nonneg D₀]
  filter_upwards [relative_window_small 30 R₀,self_mem_nhdsWithin] with τ hk hτ
  intro d m N _ v h s hs F hF
  have hτ₀ : 0 < τ := hτ
  have := h.nonempty
  have hc := h.card; have hl := h.large
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hfl := rowRate_floor (d := d)
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨-,-,s₃,s₄⟩ := rowSigma_facts h
  have hs₀ := abs_nonneg s
  have hB : (30:ℝ) ≤ 30*(1+|s|) := by linarith
  have h₁ := reset_pool_polynomial_joint (K := d) (I := Fin 0) (O := Fin m) v (rowRate d) s 1 d
    τ (30*(1+|s|)) 2 (by norm_num) rowRate_pos (by omega) hd hfl.le (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp) h.sum h.norm hτ₀.le h.bd
    (by simp; exact_mod_cast (by omega : 5*d ≤ 3*N)) (by linarith) (by linarith) (by linarith)
    (by push_cast; linarith) (by norm_num; linarith) le_rfl
    (by unfold rowRate; nlinarith) (by unfold rowRate; linarith) (by
      refine le_trans ?_ (hk s hs)
      gcongr
      · linarith
      · norm_num)
  dsimp only at h₁
  obtain ⟨A,hA,hA₂⟩ := count_ratio (d := d) (m := m) v s
  have hσ : ((d+Fintype.card (Fin 0) : ℕ):ℝ)*(N-((d+Fintype.card (Fin 0) : ℕ):ℝ))/(N*d) =
      (rowSigma d N)^2 := by rw [s₃]; simp; field_simp
  rw [hσ] at h₁
  have h₃ : (cntMean d m fun n U => |A n U/rowTilt d v s U-1|^2) ≤
      D₀*((30*(1+|s|))^14*τ)^2 := by
    rw [hA₂ (rowTilt d v s)]
    refine h₁.trans (le_of_eq ?_)
    rw [hD₀]; ring
  have ht (U : Finset (Fin N)) : 0 < rowTilt d v s U := Real.exp_pos _
  have h₄ : finalMean d m v s (fun n p => F n (referencePool p))-
      cntMean d m (fun n U => F n U*rowTilt d v s U) =
      cntMean d m fun n U => (F n U*rowTilt d v s U)*(A n U/rowTilt d v s U-1) := by
    rw [hA,← cntMean_sub]; congr 1; funext n U
    have := (ht U).ne'; field_simp
  rw [h₄]
  refine (cntMean_cauchy _ _).trans ?_
  have h₅ : Real.sqrt (cntMean d m fun n U => (A n U/rowTilt d v s U-1)^2) ≤
      Real.sqrt D₀*((30*(1+|s|))^14*τ) := by
    simp only [sq_abs] at h₃
    refine (Real.sqrt_le_sqrt h₃).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hD₀',Real.sqrt_sq (by positivity)]
  have h₆ : Real.sqrt (cntMean d m fun n U => (F n U*rowTilt d v s U)^2) ≤
      Real.exp (2*|s|-s^2/2)*Real.sqrt (cntMean d m fun n U => (F n U)^2) := by
    have h₇ : (cntMean d m fun n U => (F n U*rowTilt d v s U)^2) ≤
        (Real.exp (2*|s|-s^2/2))^2*cntMean d m fun n U => (F n U)^2 := by
      rw [← cntMean_mul]
      refine cntMean_mono fun n U => ?_
      by_cases hV : 1 < |∑ i ∈ U, v i|
      · rw [hF n U hV]; simp
      · rw [mul_pow,mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht U).le
          (rowTilt_le h s (not_lt.mp hV)) 2) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt h₇).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le]
  refine (mul_le_mul h₆ h₅ (Real.sqrt_nonneg _) (by positivity)).trans ?_
  set S := Real.sqrt (cntMean d m fun n U => (F n U)^2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have : Real.exp (2*|s|-s^2/2)*S*(Real.sqrt D₀*((30*(1+|s|))^14*τ)) =
      Real.sqrt D₀*(30^14*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*S) := by ring
  rw [this]
  have h₉ : 0 ≤ 30^14*(1+|s|)^14*Real.exp (2*|s|-s^2/2)*τ*S := by positivity
  linarith

end WindowHomogeneous
