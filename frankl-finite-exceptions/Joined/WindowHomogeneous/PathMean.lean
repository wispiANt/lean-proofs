module

public import Joined.WindowHomogeneous.PathLaw

@[expose] public section

/-! The path expectation is a positive linear functional; its marginals. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ}

abbrev PathFn (d m N : ℕ) := ℕ → (RowPos d m ≃ Fin N) → (RowPos d m ≃ Fin N) → ℝ

section linear
variable (v : Fin N → ℝ) (s : ℝ) (Φ Ψ : PathFn d m N)

theorem pathMean_add : pathMean d m v s (fun n p p' => Φ n p p'+Ψ n p p') =
    pathMean d m v s Φ+pathMean d m v s Ψ := by
  unfold pathMean
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add,← arrMean_add]
  congr 2; funext p
  rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring

theorem pathMean_mul (c : ℝ) : pathMean d m v s (fun n p p' => c*Φ n p p') =
    c*pathMean d m v s Φ := by
  unfold pathMean
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm c,← arrMean_mul _ c]
  congr 2; funext p
  rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

theorem pathMean_sub : pathMean d m v s (fun n p p' => Φ n p p'-Ψ n p p') =
    pathMean d m v s Φ-pathMean d m v s Ψ := by
  have h := pathMean_add v s Φ (fun n p p' => -1*Ψ n p p')
  rw [pathMean_mul] at h
  have h₂ : (fun n p p' => Φ n p p'-Ψ n p p') = fun n p p' => Φ n p p'+-1*Ψ n p p' := by
    funext n p p'; ring
  rw [h₂,h]; ring
end linear

variable {v : Fin N → ℝ} {τ s : ℝ}

/-- `s` lies in the window of the path. -/
structure PathOk (d N : ℕ) (v : Fin N → ℝ) (τ s : ℝ) : Prop where
  bd : ∀ x, |v x| ≤ τ
  small : 8*(|pathRate d s| *τ) ≤ 1

theorem slot_abs (hv : ∀ x, |v x| ≤ τ) (i : Fin d) (p : RowPos d m ≃ Fin N) :
    |poolSlot v i.val p| ≤ 2*τ := by
  unfold poolSlot
  rw [dite_eq_left i.isLt]
  exact (abs_sub _ _).trans (by 
    have h₁ := hv (p (Sum.inl (Sum.inl ⟨i.val,i.isLt⟩)))
    have h₂ := hv (p (Sum.inr (Sum.inl ⟨i.val,i.isLt⟩)))
    linarith)

theorem PathOk.gap (h : PathOk d N v τ s) (i : Fin d) (p : RowPos d m ≃ Fin N) :
    |pathRate d s*poolSlot v i.val p| ≤ 1/4 := by
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (slot_abs h.bd i p) (abs_nonneg (pathRate d s))
  linarith [h.small]

theorem PathOk.prob (h : PathOk d N v τ s) (i : Fin d) (p : RowPos d m ≃ Fin N) :
    0 ≤ swapProb (pathRate d s) v i.val p ∧ swapProb (pathRate d s) v i.val p ≤ 1/4 :=
  ⟨le_max_right _ _,max_le ((le_abs_self _).trans (h.gap i p)) (by norm_num)⟩

theorem PathOk.weight_nonneg (h : PathOk d N v τ s) {n : ℕ} (p : RowPos d m ≃ Fin N)
    (b : Marks d n) : 0 ≤ markWeight (pathRate d s) v p b :=
  prod_nonneg fun i _ => by
    have := h.prob i.val p
    split_ifs
    · exact this.1
    · linarith

theorem pathMean_mono (h : PathOk d N v τ s) {Φ Ψ : PathFn d m N}
    (hh : ∀ n p p', Φ n p p' ≤ Ψ n p p') : pathMean d m v s Φ ≤ pathMean d m v s Ψ :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (arrMean_mono fun p => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hh _ _ _) (h.weight_nonneg p b))
      (reset_count_mass_nonneg _ (by unfold rowRate; positivity) n)

theorem pathMean_nonneg (h : PathOk d N v τ s) {Φ : PathFn d m N}
    (hh : ∀ n p p', 0 ≤ Φ n p p') : 0 ≤ pathMean d m v s Φ := by
  have := pathMean_mono h (Φ := fun _ _ _ => 0*0) (Ψ := Φ) (by simpa using hh)
  rwa [pathMean_mul,zero_mul] at this

theorem pathMean_abs (h : PathOk d N v τ s) {Φ Ψ : PathFn d m N}
    (hh : ∀ n p p', |Φ n p p'| ≤ Ψ n p p') : |pathMean d m v s Φ| ≤ pathMean d m v s Ψ := by
  refine abs_le.mpr ⟨?_,pathMean_mono h fun n p p' => (le_abs_self _).trans (hh n p p')⟩
  have := pathMean_mono h (Φ := fun n p p' => -1*Ψ n p p') (Ψ := Φ) fun n p p' => by
    linarith [neg_abs_le (Φ n p p'),hh n p p']
  rw [pathMean_mul] at this; linarith

theorem pathMean_cauchy (h : PathOk d N v τ s) (Φ Ψ : PathFn d m N) :
    |pathMean d m v s (fun n p p' => Φ n p p'*Ψ n p p')| ≤
      Real.sqrt (pathMean d m v s fun n p p' => (Φ n p p')^2)*
        Real.sqrt (pathMean d m v s fun n p p' => (Ψ n p p')^2) := by
  have h₀ := pathMean_nonneg h (Φ := fun n p p' => (Φ n p p')^2) fun n p p' => sq_nonneg _
  rw [← Real.sqrt_mul h₀]
  refine Real.abs_le_sqrt ?_
  have hq (x : ℝ) : 0 ≤ (pathMean d m v s fun n p p' => (Φ n p p')^2)*(x*x)+
      (2*pathMean d m v s fun n p p' => Φ n p p'*Ψ n p p')*x+
      pathMean d m v s fun n p p' => (Ψ n p p')^2 := by
    have h₁ := pathMean_nonneg h (Φ := fun n p p' => (x*Φ n p p'+Ψ n p p')^2)
      fun n p p' => sq_nonneg _
    have h₂ : (fun n p p' => (x*Φ n p p'+Ψ n p p')^2) = fun n p p' =>
        ((x*x)*(Φ n p p')^2+(2*x)*(Φ n p p'*Ψ n p p'))+(Ψ n p p')^2 := by
      funext n p p'; ring
    rw [h₂,pathMean_add,pathMean_add,pathMean_mul,pathMean_mul] at h₁
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- The arrangement at time `0` is uniform and independent of the count. -/
theorem pathMean_start (v : Fin N → ℝ) (s : ℝ) (H : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    pathMean d m v s (fun n p _ => H n p) =
      ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*arrMean (H n) := by
  unfold pathMean
  refine sum_congr rfl fun n _ => ?_
  congr 2; funext p
  rw [← sum_mul]
  unfold markWeight
  rw [sum_marks]; simp

/-- Expectation of a function of `L` and the arrangement at time `s`. -/
noncomputable def finalMean (d m : ℕ) [NeZero d] (v : Fin N → ℝ) (s : ℝ)
    (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) : ℝ :=
  ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
    arrMean fun p : RowPos d m ≃ Fin N =>
      pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n p*F n p

variable [NeZero d]

theorem count_le (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) : n.val ≤ d := by
  have := rowRate_floor (d := d); have := n.isLt; omega

theorem pathMean_final (v : Fin N → ℝ) (s : ℝ) (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    pathMean d m v s (fun n _ p' => F n p') = finalMean d m v s F := by
  rw [pathMean_reverse]
  unfold finalMean
  refine sum_congr rfl fun n _ => ?_
  congr 2; funext p
  rw [← sum_mul,backWeight_sum s v (count_le n)]

theorem finalMean_pool (v : Fin N → ℝ) (s : ℝ) (f : Finset (Fin N) → ℝ) :
    finalMean d m v s (fun _ p => f (referencePool p)) = rowMean d m v (rowRate d) s f :=
  (rowMean_repr v _ s rowRate_floor.le f).symm

end WindowHomogeneous
