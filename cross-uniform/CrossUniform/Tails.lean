module

public import CrossUniform.Steps

@[expose] public section

namespace CrossUniform.Numeric
noncomputable section

def seq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => seq f j * f j

theorem seq_nn {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) (j : ℕ) : 0 ≤ seq f j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih => exact mul_nonneg ih (h j)

theorem seq_le_one {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) (hl : ∀ j, f j ≤ 1) (j : ℕ) :
    seq f j ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (mul_le_mul_of_nonneg_left (hl j) (seq_nn h j)).trans (by simpa)

/-- L and U are the cumulative masses H at −j and j divided by D. -/
structure Tails (w : ℝ) (c b L U : ℕ → ℝ) : Prop where
  wp : 0 < w
  wl : w < 1
  cnn : ∀ j, 0 ≤ c j
  bnn : ∀ j, 0 ≤ b j
  cl : ∀ j, c j < 1
  bl : ∀ j, b j < 1
  anti : Antitone c
  low : ∀ j, L j - L (j+1) = w^j * seq c j
  high : ∀ j, w^(j+1)*(U (j+1)-U j) = seq b j
  zero : L 0 = U 0
  finite : ∃ n, ∀ j ≥ n, L j = 0

variable {w : ℝ} {c b L U : ℕ → ℝ}

def rem (w : ℝ) (c L : ℕ → ℝ) (j : ℕ) := w^j * seq c j - (1-w)*L j

theorem backward (P : ℕ → Prop) (step : ∀ j, P (j+1) → P j)
    (base : ∃ n, ∀ j ≥ n, P j) : ∀ j, P j := by
  obtain ⟨n,h⟩ := base
  suffices ∀ d j, n ≤ j+d → P j from fun j => this n j (by omega)
  intro d
  induction d with
  | zero => intro j hj;exact h j (by omega)
  | succ d ih => intro j hj;exact step j (ih (j+1) (by omega))

namespace Tails
variable (h : Tails w c b L U)
include h

theorem low_nn (j : ℕ) : 0 ≤ L j := by
  apply backward (fun j => 0 ≤ L j) _ _ j
  · intro i hi
    exact hi.trans (sub_nonneg.mp ((mul_nonneg (pow_nonneg h.wp.le i) (seq_nn h.cnn i)).trans (h.low i).ge))
  obtain ⟨n,hn⟩ := h.finite
  exact ⟨n,fun i hi => (hn i hi).ge⟩

theorem low_zero : 1 ≤ L 0 := by
  have := h.low 0
  simp only [seq,pow_zero,one_mul] at this
  linarith [h.low_nn 1]

theorem low_compare (i j : ℕ) (hi : i ≤ j) : L (j+1) ≤ w*c i * L j := by
  apply backward (fun j => i ≤ j → L (j+1) ≤ w*c i * L j) _ _ j hi
  · intro k ih hik
    have le := ih (by omega)
    have e : L (k+1)-L (k+2) ≤ w*c i*(L k-L (k+1)) := by
      rw [h.low,h.low,seq,pow_succ]
      have he := mul_le_mul_of_nonneg_left (h.anti hik)
        (mul_nonneg (mul_nonneg (pow_nonneg h.wp.le k) h.wp.le) (seq_nn h.cnn k))
      linarith only [he]
    linarith only [le,e]
  obtain ⟨n,hn⟩ := h.finite
  exact ⟨n,fun k hk _ => by rw [hn k hk,hn (k+1) (by omega),mul_zero]⟩

theorem below (j : ℕ) : L j ≤ w^j * seq c j * L 0 := by
  induction j with
  | zero => simp [seq]
  | succ j ih =>
    apply (h.low_compare j j le_rfl).trans
    apply (mul_le_mul_of_nonneg_left ih (mul_nonneg h.wp.le (h.cnn j))).trans
    rw [seq,pow_succ]
    exact le_of_eq (by ring)

theorem kappa : 0 < 1-(1-w)*L 0 ∧ 1-(1-w)*L 0 < 1 := by
  have hl := h.low_zero
  have he := h.low 0
  simp only [seq,pow_zero,one_mul] at he
  have hu := h.low_compare 0 0 le_rfl
  have hd := mul_lt_mul_of_pos_right (h.cl 0) (mul_pos h.wp (show 0 < L 0 by linarith))
  constructor
  · linarith
  · linarith [mul_pos (sub_pos.mpr h.wl) (show 0 < L 0 by linarith)]

theorem rem_lower (j : ℕ) :
    (1-(1-w)*L 0) * (w^j * seq c j) ≤ rem w c L j := by
  unfold rem
  linarith only [mul_le_mul_of_nonneg_left (h.below j) (sub_nonneg.mpr h.wl.le)]

theorem rem_nn (j : ℕ) : 0 ≤ rem w c L j :=
  (mul_nonneg h.kappa.1.le (mul_nonneg (pow_nonneg h.wp.le j) (seq_nn h.cnn j))).trans
    (h.rem_lower j)

theorem drop (j : ℕ) :
    rem w c L j - rem w c L (j+1) = w^(j+1)*seq c j*(1-c j) := by
  unfold rem
  rw [pow_succ,seq]
  linarith only [congrArg (fun z => (1-w)*z) (h.low j)]

end Tails
end
end CrossUniform.Numeric
