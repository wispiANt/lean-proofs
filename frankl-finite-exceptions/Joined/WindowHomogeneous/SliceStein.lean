module

public import Joined.WindowHomogeneous.RowTail

@[expose] public section

/-! Stein's identity on the slice, to second order: with the uniform law on the rows,
`(N/(N-d))E[Vφ(V)] = Eφ'(V)+(κ₃/2)Eφ''(V)+O(τ/r+τ²+1/d)`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ : ℝ}

/-- The uniform mean over the rows. -/
noncomputable def uniMean (d m : ℕ) [NeZero d] (v : Fin N → ℝ) (φ : ℝ → ℝ) : ℝ :=
  countMean d m v 0 0 φ

theorem uniMean_eq (φ : ℝ → ℝ) : uniMean d m v φ =
    arrMean fun p : RowPos d m ≃ Fin N => φ (rowScore v (rowSlots d m) p) := by
  unfold uniMean countMean pairWeight; simp

theorem rowMean_zero [Nonempty (RowPos d m ≃ Fin N)] {l : ℝ} (hl : ⌊l+l⌋₊ ≤ d) (φ : ℝ → ℝ) :
    rowMean d m v l 0 (fun U => φ (∑ i ∈ U, v i)) = uniMean d m v φ := by
  have h (ψ : ℝ → ℝ) (n : ℕ) : countMean d m v (-0*d/l) n ψ = uniMean d m v ψ := by
    rw [uniMean_eq]; unfold countMean pairWeight; simp
  have h₁ := rowMean_const (d := d) (m := m) v l 0 hl 1
  rw [show (fun _ : Finset (Fin N) => (1:ℝ)) = fun U => (fun _ : ℝ => (1:ℝ)) (∑ i ∈ U, v i)
    from rfl,rowMean_eq v l 0 hl (fun _ => 1)] at h₁
  rw [rowMean_eq v l 0 hl φ]
  simp only [h] at h₁ ⊢
  have h₂ : uniMean d m v (fun _ => 1) = 1 := by rw [uniMean_eq]; exact arrMean_const 1
  rw [h₂,← sum_mul,mul_one] at h₁
  rw [← sum_mul,h₁,one_mul]

theorem slot_swap (φ : ℝ → ℝ) {t u : RowPos d m}
    (h : t ∈ rowSlots d m ↔ u ∈ rowSlots d m) :
    arrMean (fun p : RowPos d m ≃ Fin N => v (p u)*φ (rowScore v (rowSlots d m) p)) =
      arrMean (fun p : RowPos d m ≃ Fin N => v (p t)*φ (rowScore v (rowSlots d m) p)) := by
  have he (x : RowPos d m) : Equiv.swap t u x ∈ rowSlots d m ↔ x ∈ rowSlots d m := by
    by_cases h₁ : x = t
    · rw [h₁,Equiv.swap_apply_left,h]
    · by_cases h₂ : x = u
      · rw [h₂,Equiv.swap_apply_right,h]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [← arrMean_relabel (Equiv.swap t u)]
  congr 1; funext p
  change v ((Equiv.swap t u).trans p u)*φ (rowScore v (rowSlots d m) ((Equiv.swap t u).trans p)) = _
  rw [rowScore_relabel _ he]
  simp

/-- One position of the row carries `V/d`. -/
theorem slot_mean (φ : ℝ → ℝ) {t : RowPos d m} (ht : t ∈ rowSlots d m) :
    d*arrMean (fun p : RowPos d m ≃ Fin N => v (p t)*φ (rowScore v (rowSlots d m) p)) =
      uniMean d m v (fun x => x*φ x) := by
  have h (u : RowPos d m) (hu : u ∈ rowSlots d m) :
      arrMean (fun p : RowPos d m ≃ Fin N => v (p u)*φ (rowScore v (rowSlots d m) p)) =
      arrMean (fun p : RowPos d m ≃ Fin N => v (p t)*φ (rowScore v (rowSlots d m) p)) := by
    exact slot_swap φ (by simp [ht,hu])
  have h₁ : uniMean d m v (fun x => x*φ x) = ∑ u ∈ rowSlots d m,
      arrMean (fun p : RowPos d m ≃ Fin N => v (p u)*φ (rowScore v (rowSlots d m) p)) := by
    rw [uniMean_eq]; unfold arrMean
    rw [← sum_div,sum_comm]; congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_mul]; rfl
  rw [h₁,sum_congr rfl h,sum_const,card_rowSlots,nsmul_eq_mul]

theorem slot_mean_out (h : RowScores d m N v τ) (φ : ℝ → ℝ) {t : RowPos d m}
    (ht : t ∉ rowSlots d m) :
    ((N:ℝ)-d)*arrMean (fun p : RowPos d m ≃ Fin N => v (p t)*φ (rowScore v (rowSlots d m) p)) =
      -uniMean d m v (fun x => x*φ x) := by
  have h₀ (u : RowPos d m) (hu : u ∈ (rowSlots d m)ᶜ) :
      arrMean (fun p : RowPos d m ≃ Fin N => v (p u)*φ (rowScore v (rowSlots d m) p)) =
      arrMean (fun p : RowPos d m ≃ Fin N => v (p t)*φ (rowScore v (rowSlots d m) p)) := by
    rw [mem_compl] at hu
    exact slot_swap φ (by simp [ht,hu])
  have h₁ : -uniMean d m v (fun x => x*φ x) = ∑ u ∈ (rowSlots d m)ᶜ,
      arrMean (fun p : RowPos d m ≃ Fin N => v (p u)*φ (rowScore v (rowSlots d m) p)) := by
    rw [uniMean_eq]; unfold arrMean
    rw [← sum_div,sum_comm,← neg_div,← sum_neg_distrib]; congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_mul]
    have h₂ := sum_add_sum_compl (rowSlots d m) (fun u => v (p u))
    rw [Equiv.sum_comp p v,h.sum] at h₂
    have h₃ : ∑ u ∈ (rowSlots d m)ᶜ, v (p u) = -rowScore v (rowSlots d m) p := by
      unfold rowScore; linarith
    rw [h₃]; ring
  rw [h₁,sum_congr rfl h₀,sum_const,card_compl,card_rowSlots,nsmul_eq_mul]
  have : Fintype.card (RowPos d m) = N := by simp; have := h.card; omega
  rw [this,Nat.cast_sub (by have := h.card; omega)]

/-- The error of Stein's identity. -/
noncomputable def steinErr (d N : ℕ) (τ : ℝ) : ℝ := 324*(d/N*τ+τ^2+1/d)

theorem slice_stein (h : RowScores d m N v τ) {φ ψ₀ ψ₁ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hL : Local φ ψ₀ ψ₁ (fun _ => 1) (fun _ => 1) B τ) :
    |(N:ℝ)/(N-d)*uniMean d m v (fun x => x*φ x)-(uniMean d m v ψ₀+
        d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))*uniMean d m v ψ₁)| ≤ B*steinErr d N τ := by
  have := h.nonempty
  have hl := h.large; have hc := h.card
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hNd : (d:ℝ) < N := by exact_mod_cast (by omega : d < N)
  have hs := row_slots (d := d) (m := m)
  have h₁ := fresh_step (L := Fin N) (c := 0) hs (NeZero.pos d)
    (by rw [card_rowSlots]; omega) h.bd (by simp) (by linarith [h.small,h.pos]) hd
    (by simp; omega) h.sum (by simpa using h.norm) hB hL
  rw [card_rowSlots,Fintype.card_fin] at h₁
  have h₂ : arrMean (fun p : RowPos d m ≃ Fin N =>
      pairWeight v (slotL d m) (slotR d m) 0 0 p*pairGap v (slotL d m) (slotR d m) 0 p*
        φ (rowScore v (rowSlots d m) p)) =
      arrMean (fun p : RowPos d m ≃ Fin N => v (p (slotL d m 0))*
        φ (rowScore v (rowSlots d m) p))-
      arrMean (fun p : RowPos d m ≃ Fin N => v (p (slotR d m 0))*
        φ (rowScore v (rowSlots d m) p)) := by
    unfold arrMean; rw [← sub_div,← sum_sub_distrib]; congr 1
    refine sum_congr rfl fun p _ => ?_
    unfold pairWeight pairGap; simp; ring
  have h₃ := slot_mean (v := v) φ (hs.memα 0 (NeZero.pos d))
  have h₄ := slot_mean_out h φ (hs.memβ 0 (NeZero.pos d))
  have h₅ : arrMean (fun p : RowPos d m ≃ Fin N =>
      pairWeight v (slotL d m) (slotR d m) 0 0 p*(1:ℝ)) = 1 := by
    unfold pairWeight; simp only [range_zero,prod_empty,mul_one]; exact arrMean_const 1
  rw [h₂,h₅] at h₁
  set x := arrMean (fun p : RowPos d m ≃ Fin N => v (p (slotL d m 0))*
        φ (rowScore v (rowSlots d m) p))
  set y := arrMean (fun p : RowPos d m ≃ Fin N => v (p (slotR d m 0))*
        φ (rowScore v (rowSlots d m) p))
  set E := uniMean d m v (fun x => x*φ x)
  have h₆ : (N:ℝ)/(N-d)*E = d*(x-y) := by
    have hp : (0:ℝ) < N-d := by linarith
    have hy : y = -E/(N-d) := by rw [eq_div_iff hp.ne']; linarith
    rw [mul_sub,h₃,hy]; field_simp; ring
  rw [h₆]
  refine h₁.trans ?_
  unfold steinErr
  have := h.pos
  rw [mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h₇ : 54*(d:ℝ)/N*(16*|0|+6)*τ = 324*(d/N*τ) := by simp; ring
  rw [h₇]
  have : 0 ≤ τ^2+1/(d:ℝ) := by positivity
  linarith

/-- Weights for global bounds. -/
theorem Smooth.global {φ ψ₀ ψ₁ : ℝ → ℝ} {B : ℝ} (h : Smooth φ ψ₀ ψ₁ B) (hτ : 0 ≤ τ) :
    Local φ ψ₀ ψ₁ (fun _ => 1) (fun _ => 1) B τ := by
  have := h.localize hτ (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ h => absurd trivial h)
  simpa using this

/-- First order only: `φ'` bounded and Lipschitz. -/
theorem global_first {φ ψ₀ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hd : ∀ x, HasDerivAt φ (ψ₀ x) x) (hb : ∀ x, |ψ₀ x| ≤ B)
    (hl : ∀ x y, |ψ₀ x-ψ₀ y| ≤ B*|x-y|) :
    Local φ ψ₀ (fun _ => 0) (fun _ => 1) (fun _ => 1) (B/τ) τ := by
  have h₀ : B ≤ B/τ := by rw [le_div_iff₀ hτ]; nlinarith
  have h₁ : 0 ≤ B/τ := by positivity
  refine ⟨by simp,by simp,fun u => ?_,fun u => by simpa using h₁,fun u u' _ => ?_,
    fun u u' _ => by simp; positivity,fun u x _ => ?_,fun u x _ => ?_⟩
  · rw [mul_one]; exact (hb u).trans h₀
  · rw [mul_one]
    exact (hl _ _).trans (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))
  · have := taylor_one hB hd hl u x
    have h₂ : B/τ*(τ*x^2)*1 = B*x^2 := by field_simp
    rw [h₂,mul_zero,sub_zero]; exact this
  · have := hl (x+u) u
    rw [add_sub_cancel_right] at this
    have h₂ : B/τ*(τ*|x|)*1 = B*|x| := by field_simp
    rw [h₂,mul_zero,sub_zero]; exact this

end WindowHomogeneous
