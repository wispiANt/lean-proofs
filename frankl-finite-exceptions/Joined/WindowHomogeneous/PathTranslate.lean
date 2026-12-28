module

public import Joined.WindowHomogeneous.PathBackward

@[expose] public section

/-! Lemma 12.4(a),(b) on the row path, tested on the count and the row at time `s`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} {v : Fin N → ℝ} {τ s : ℝ}

theorem pathRate_neg (s : ℝ) : pathRate d (-s) = -pathRate d s := by unfold pathRate; ring

theorem slot_neg (v : Fin N → ℝ) (i : ℕ) (p : RowPos d m ≃ Fin N) :
    poolSlot (-v) i p = -poolSlot v i p := by
  unfold poolSlot; split_ifs
  · simp only [Pi.neg_apply]; ring
  · simp

theorem swapProb_neg (c : ℝ) (v : Fin N → ℝ) (i : ℕ) (p : RowPos d m ≃ Fin N) :
    swapProb (-c) (-v) i p = swapProb c v i p := by
  unfold swapProb; rw [slot_neg,neg_mul_neg]

theorem pathMean_neg (v : Fin N → ℝ) (s : ℝ) (Φ : PathFn d m N) :
    pathMean d m (-v) (-s) Φ = pathMean d m v s Φ := by
  unfold pathMean markWeight; simp only [pathRate_neg,swapProb_neg]

theorem PathOk.neg (h : PathOk d N v τ s) : PathOk d N (-v) τ (-s) :=
  ⟨fun x => by simpa using h.bd x,by rw [pathRate_neg,abs_neg]; exact h.small⟩

variable [NeZero d]

theorem rate_eq (s : ℝ) : pathRate d s = 10*s := by
  have : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold pathRate rowRate; field_simp

theorem finalMean_neg (v : Fin N → ℝ) (s : ℝ) (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    finalMean d m (-v) (-s) F = finalMean d m v s F := by
  rw [← pathMean_final,← pathMean_final,pathMean_neg]

theorem backDrift_neg (v : Fin N → ℝ) (s : ℝ) (n : ℕ) (p : RowPos d m ≃ Fin N) :
    backDrift d m (-v) (-s) n p = -backDrift d m v s n p := by
  unfold backDrift
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pathRate_neg,swapProb_neg,slot_neg,neg_mul_neg]; ring

theorem RowScores.neg (h : RowScores d m N v τ) : RowScores d m N (-v) τ :=
  ⟨fun x => by simpa using h.bd x,by simp [h.sum],by simpa using h.norm,h.card,h.large,h.pos,h.small⟩

theorem RowScores.path (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1) : PathOk d N v τ s :=
  ⟨h.bd,by rw [rate_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10)]; linarith⟩

theorem RowScores.inv_le (h : RowScores d m N v τ) : 1 ≤ 2*(d*τ^2) := by
  have h₁ : (d:ℝ)*∑ x, (v x)^2 ≤ d*(N*τ^2) := by
    refine mul_le_mul_of_nonneg_left ((sum_le_sum (g := fun _ => τ^2) fun x _ => ?_).trans ?_)
      (Nat.cast_nonneg _)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bd x) 2
    · simp
  rw [h.norm] at h₁
  have h₂ : (2:ℝ) ≤ N := by have := h.card; have := h.large; exact_mod_cast (by omega : 2 ≤ N)
  by_contra h₃
  have h₄ : (N:ℝ)*(d*τ^2) ≤ N*(1/2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem drift_bound_pos (h : RowScores d m N v τ) (hs₀ : 0 ≤ s) (hs : 80*(|s| *τ) ≤ 1) :
    finalMean d m v s (fun n p => (backDrift d m v s n p-s)^2) ≤ (19*s*τ)^2 := by
  have := h.nonempty
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  unfold finalMean
  rw [sum_congr rfl fun n _ => by rw [drift_energy (h.path hs) hs₀ n]]
  have h₁ := poisson_backward_reference_energy (K := d) (I := Fin 0) (O := Fin m) (α := Fin N)
    v s d (rowRate d) τ hs₀ hd rowRate_pos h.pos.le (by
      change 2*pathRate d s*τ ≤ 1
      rw [rate_eq]; rw [abs_of_nonneg hs₀] at hs; have := mul_nonneg hs₀ h.pos.le; linarith)
    rowRate_floor.le h.bd h.sum (by simpa using h.norm)
    (by simp; have := h.card; have := h.large; omega)
  refine h₁.trans ?_
  change 32*(pathRate d s)^2*rowRate d*τ^2/d+2*s^2/rowRate d ≤ _
  rw [rate_eq]
  have h₂ : 1/(d:ℝ) ≤ 2*τ^2 := by rw [div_le_iff₀ hd]; linarith [h.inv_le]
  have h₃ : 32*(10*s)^2*rowRate d*τ^2/d+2*s^2/rowRate d = 320*s^2*τ^2+20*s^2*(1/d) := by
    unfold rowRate; field_simp; ring
  rw [h₃]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg s),mul_nonneg (sq_nonneg s) (sq_nonneg τ)]

theorem drift_bound (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1) :
    finalMean d m v s (fun n p => (backDrift d m v s n p-s)^2) ≤ (19*|s| *τ)^2 := by
  rcases le_total 0 s with h₀ | h₀
  · rw [abs_of_nonneg h₀]; exact drift_bound_pos h h₀ hs
  · have h₁ := drift_bound_pos h.neg (s := -s) (by linarith) (by rwa [abs_neg])
    rw [finalMean_neg] at h₁
    rw [abs_of_nonpos h₀]
    refine le_trans (le_of_eq ?_) h₁
    congr 1; funext n p; rw [backDrift_neg]; ring

theorem finalMean_cauchy (h : PathOk d N v τ s) (F G : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    |finalMean d m v s (fun n p => F n p*G n p)| ≤
      Real.sqrt (finalMean d m v s fun n p => (F n p)^2)*
        Real.sqrt (finalMean d m v s fun n p => (G n p)^2) := by
  have := pathMean_cauchy h (fun n _ p' => F n p') (fun n _ p' => G n p')
  rwa [pathMean_final v s (fun n p => F n p*G n p),pathMean_final v s (fun n p => (F n p)^2),
    pathMean_final v s (fun n p => (G n p)^2)] at this

/-- 12.4(b): `|E[F(L,U_s)(V₀-V_s-s)]| ≤ 19|s|τ‖F‖₂`. -/
theorem score_translate (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1)
    (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    |pathMean d m v s (fun n p p' => F n p'*arrScore v p)-
        finalMean d m v s (fun n p => F n p*(arrScore v p+s))| ≤
      Real.sqrt (finalMean d m v s fun n p => (F n p)^2)*(19*|s| *τ) := by
  have ho := h.path hs
  have h₁ : pathMean d m v s (fun n p p' => F n p'*arrScore v p)-
      finalMean d m v s (fun n p => F n p*(arrScore v p+s)) =
      finalMean d m v s (fun n p => F n p*(backDrift d m v s n p-s)) := by
    have e₁ : (fun n p => F n p*(backDrift d m v s n p-s)) = fun n p =>
      F n p*backDrift d m v s n p-F n p*s := by funext n p; ring
    rw [e₁,← pathMean_final v s (fun n p => F n p*backDrift d m v s n p-F n p*s),pathMean_sub,
      pathMean_final v s (fun n p => F n p*backDrift d m v s n p),← pathMean_back ho,
      ← pathMean_sub,← pathMean_final,← pathMean_sub]
    congr 1; funext n p p'; ring
  rw [h₁]
  refine (finalMean_cauchy ho _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt (drift_bound h hs)).trans (le_of_eq (Real.sqrt_sq ?_))
  have := h.pos; positivity

end WindowHomogeneous
