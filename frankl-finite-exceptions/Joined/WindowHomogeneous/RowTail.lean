module

public import Joined.WindowHomogeneous.RowDerivative
public import Joined.WindowHomogeneous.Step
public import Joined.WindowMerge.TiltedLinearTail

@[expose] public section

/-! Linearity, positivity and exponential moments of the row law. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} [NeZero d]

theorem rowMean_repr (v : Fin N → ℝ) (l s : ℝ) (hl : ⌊l+l⌋₊ ≤ d) (f : Finset (Fin N) → ℝ) :
    rowMean d m v l s f = ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*
      arrMean fun p : RowPos d m ≃ Fin N =>
        pairWeight v (slotL d m) (slotR d m) (-s*d/l) n p*f (referencePool p) := by
  unfold rowMean
  rw [← poisson_pool_joint_expectation,Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  unfold arrMean
  rw [mul_div_assoc',mul_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have : ∏ j ∈ range n.val, (1+-s*d/l*poolSlot v j p) =
      pairWeight v (slotL d m) (slotR d m) (-s*d/l) n p := prod_congr rfl fun i hi => by
    rw [poolSlot_eq v (by have := mem_range.mp hi; omega)]
  rw [this]; ring

theorem rowMean_add (v : Fin N → ℝ) (l s : ℝ) (hl : ⌊l+l⌋₊ ≤ d) (f g : Finset (Fin N) → ℝ) :
    rowMean d m v l s (fun U => f U+g U) = rowMean d m v l s f+rowMean d m v l s g := by
  rw [rowMean_repr v l s hl,rowMean_repr v l s hl,rowMean_repr v l s hl,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add,← arrMean_add]
  congr 2; funext p; ring

theorem rowMean_mul (v : Fin N → ℝ) (l s : ℝ) (hl : ⌊l+l⌋₊ ≤ d) (c : ℝ)
    (f : Finset (Fin N) → ℝ) :
    rowMean d m v l s (fun U => c*f U) = c*rowMean d m v l s f := by
  rw [rowMean_repr v l s hl,rowMean_repr v l s hl,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm c,← arrMean_mul _ c]
  congr 2; funext p; ring

theorem rowMean_sub (v : Fin N → ℝ) (l s : ℝ) (hl : ⌊l+l⌋₊ ≤ d) (f g : Finset (Fin N) → ℝ) :
    rowMean d m v l s (fun U => f U-g U) = rowMean d m v l s f-rowMean d m v l s g := by
  have h := rowMean_add (m := m) v l s hl f (fun U => -1*g U)
  rw [rowMean_mul v l s hl] at h
  have h₂ : (fun U => f U-g U) = fun U => f U+-1*g U := by funext U; ring
  rw [h₂,h]; ring

theorem rowMean_mono {v : Fin N → ℝ} {τ l s : ℝ} (hv : ∀ x, |v x| ≤ τ) (hl₀ : 0 ≤ l)
    (hl : ⌊l+l⌋₊ ≤ d) (hc : 8*(|-s*d/l| *τ) ≤ 1) {f g : Finset (Fin N) → ℝ}
    (h : ∀ U, f U ≤ g U) : rowMean d m v l s f ≤ rowMean d m v l s g := by
  rw [rowMean_repr v l s hl,rowMean_repr v l s hl]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (arrMean_mono fun p =>
    mul_le_mul_of_nonneg_left (h _) (pairWeight_pos hv hc p).le)
      (reset_count_mass_nonneg l hl₀ n)

theorem rowMean_const [Nonempty (RowPos d m ≃ Fin N)] (v : Fin N → ℝ) (l s : ℝ)
    (hl : ⌊l+l⌋₊ ≤ d) (c : ℝ) : rowMean d m v l s (fun _ => c) = c := by
  have h : rowMean d m v l s (fun _ => 1) = 1 := tilted_pool_mass v l _ hl
  have h₂ := rowMean_mul (m := m) v l s hl c (fun _ => 1)
  simp only [mul_one] at h₂
  rw [h₂,h,mul_one]

/-- What is used about the scores of a row, with `l = d/10` pairs. -/
structure RowScores (d m N : ℕ) (v : Fin N → ℝ) (τ : ℝ) : Prop where
  bd : ∀ x, |v x| ≤ τ
  sum : ∑ x, v x = 0
  norm : (d:ℝ)*∑ x, (v x)^2 = (N:ℝ)-1
  card : d+d+m = N
  large : 6 ≤ d
  pos : 0 < τ
  small : 8*τ ≤ 1

theorem RowScores.nonempty {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ) :
    Nonempty (RowPos d m ≃ Fin N) :=
  ⟨Fintype.equivOfCardEq (by simp; have := h.card; omega)⟩

/-- The number of pairs in the row law, as for a merge of two rows. -/
noncomputable def rowRate (d : ℕ) : ℝ := d/10

theorem rowRate_pos : 0 < rowRate d := by
  have : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  unfold rowRate; positivity

theorem rowRate_floor : ⌊rowRate d+rowRate d⌋₊ < d := by
  have : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [Nat.floor_lt (by unfold rowRate; positivity)]
  unfold rowRate; linarith

theorem rowRate_drift (s : ℝ) : |-s*d/rowRate d| = 10*|s| := by
  have : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h : -s*d/rowRate d = -(10*s) := by unfold rowRate; field_simp
  rw [h,abs_neg,abs_mul]; norm_num

variable {v : Fin N → ℝ} {τ s θ : ℝ}

/-- `E_s exp(θ(V+s)) ≤ 2exp(36θ²)`. -/
theorem rowMean_exp (h : RowScores d m N v τ) (hs : 160*(|s| *τ) ≤ 1) (hs' : 10*s^2 ≤ d)
    (hθ : 16*(|θ| *τ) ≤ 1) (hθ' : 60*|θ*s| ≤ d) :
    rowMean d m v (rowRate d) s (fun U => Real.exp (θ*((∑ i ∈ U, v i)+s))) ≤
      2*Real.exp (36*θ^2) := by
  have := h.nonempty
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hc := h.card
  have hl := h.large
  have hf : ⌊rowRate d+rowRate d⌋₊*4 ≤ N := by
    have h₁ : ((⌊rowRate d+rowRate d⌋₊ : ℕ) : ℝ) ≤ rowRate d+rowRate d :=
      Nat.floor_le (by linarith [rowRate_pos (d := d)])
    have h₂ : ((⌊rowRate d+rowRate d⌋₊*4 : ℕ) : ℝ) ≤ (d:ℝ) := by
      push_cast; unfold rowRate at h₁ ⊢; linarith
    have h₃ : ⌊rowRate d+rowRate d⌋₊*4 ≤ d := by exact_mod_cast h₂
    omega
  have h₁ := poisson_tilted_linear_exp (K := d) (I := Fin 0) (O := Fin m) (M := N)
    (by omega) v 1 d τ s (rowRate d) θ hd h.pos.le rowRate_pos (by simp) h.bd h.sum h.norm
    (N-2*⌊rowRate d+rowRate d⌋₊) (by omega) (by omega) rowRate_floor.le (by omega)
    (by rw [rowRate_drift]; linarith) (by linarith) (by unfold rowRate; linarith)
    (by
      rw [abs_div,abs_of_pos rowRate_pos,div_le_iff₀ rowRate_pos]
      unfold rowRate; linarith)
  simpa [rowMean] using h₁

/-- `E_s F ≤ 2C exp(a|θ|...)` for `F` below an exponential of the score. -/
theorem rowMean_le_exp (h : RowScores d m N v τ) (hs : 160*(|s| *τ) ≤ 1) (hs' : 10*s^2 ≤ d)
    (hθ : 16*(|θ| *τ) ≤ 1) (hθ' : 60*|θ*s| ≤ d) {A : ℝ} (hA : 0 ≤ A)
    {f : Finset (Fin N) → ℝ} (hf : ∀ U, f U ≤ A*Real.exp (θ*∑ i ∈ U, v i)) :
    rowMean d m v (rowRate d) s f ≤ 2*A*Real.exp (36*θ^2-θ*s) := by
  have h₁ := rowMean_exp h hs hs' hθ hθ'
  have hc : 8*(|-s*d/rowRate d| *τ) ≤ 1 := by
    rw [rowRate_drift]; nlinarith [mul_nonneg (abs_nonneg s) h.pos.le]
  have h₂ : rowMean d m v (rowRate d) s f ≤ rowMean d m v (rowRate d) s (fun U =>
      (A*Real.exp (-θ*s))*Real.exp (θ*((∑ i ∈ U, v i)+s))) := by
    refine rowMean_mono h.bd rowRate_pos.le rowRate_floor.le hc fun U => (hf U).trans
      (le_of_eq ?_)
    rw [mul_assoc,← Real.exp_add]; congr 2; ring
  rw [rowMean_mul v _ s rowRate_floor.le] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_of_eq ?_))
  have : Real.exp (36*θ^2-θ*s) = Real.exp (36*θ^2)*Real.exp (-θ*s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

end WindowHomogeneous
