module

public import CrossUniform.Tails

@[expose] public section

namespace CrossUniform.Numeric
noncomputable section

theorem root_pow {w : ℝ} (hw : 0 ≤ w) (j : ℕ) : root (w^j) = root w ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,root_mul (pow_nonneg hw _) hw,ih,pow_succ]

variable {w : ℝ} {c b L U : ℕ → ℝ}

/-- Pointwise input needed only while P has not yet vanished. -/
def Active (w : ℝ) (c b : ℕ → ℝ) :=
  ∀ j, 0 < seq c j →
    c j ≤ b j ∧ root w*(1-c j) < 1-b j ∧
    root w^(j+1)*(1+root (b j)) ≤ 1+root w*root (c j)

def Survival (w : ℝ) (c b L : ℕ → ℝ) :=
  ∀ j : ℕ, 0 < j →
    root (seq b j) < (1-w)*L 0 + root (1-(1-w)*L 0)*root (rem w c L j)

namespace Tails
variable (h : Tails w c b L U)
include h

theorem seq_order (act : Active w c b) (j : ℕ) : seq c j ≤ seq b j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [seq,seq]
    rcases (seq_nn h.cnn j).eq_or_lt with e|e
    · rw [← e,zero_mul]
      exact mul_nonneg (seq_nn h.bnn j) (h.bnn j)
    exact mul_le_mul ih (act j e).1 (h.cnn j) (seq_nn h.bnn _)

theorem root_lower (j : ℕ) :
    root (1-(1-w)*L 0) * (root w ^ j * root (seq c j)) ≤ root (rem w c L j) := by
  have hn := seq_nn h.cnn j
  have he := root_mono (mul_nonneg h.kappa.1.le (mul_nonneg (pow_nonneg h.wp.le j) hn)) (h.rem_lower j)
  rwa [root_mul h.kappa.1.le (mul_nonneg (pow_nonneg h.wp.le j) hn),
    root_mul (pow_nonneg h.wp.le j) hn,root_pow h.wp.le] at he

theorem strict_drop (act : Active w c b) {j : ℕ} (hp : 0 < seq c j) :
    root (1-(1-w)*L 0) * (root (rem w c L j)-root (rem w c L (j+1))) <
      root (seq b j)-root (seq b (j+1)) := by
  let z := root w
  let A := root (1-(1-w)*L 0)
  let P := root (seq c j)
  let Q := root (seq b j)
  let T := root (rem w c L j)
  let V := root (rem w c L (j+1))
  have hz : 0 < z := root_pos h.wp
  have hA : 0 < A := root_pos h.kappa.1
  have hP : 0 < P := root_pos hp
  have hPQ : P ≤ Q := root_mono hp.le (h.seq_order act j)
  have hq : 0 < 1-root (b j) := by nlinarith [root_sq (h.bnn j),h.bl j]
  have h1 : A*(z^j*P) ≤ T := h.root_lower j
  have h2 := h.root_lower (j+1)
  rw [seq,root_mul hp.le (h.cnn j),pow_succ] at h2
  have hl : A*(z^j*P)*(1+z*root (c j)) ≤ T+V := by
    change A*(z^j*z*(P*root (c j))) ≤ V at h2
    linarith only [h1,h2]
  have hsum : 0 < T+V := add_pos_of_pos_of_nonneg
    ((mul_pos hA (mul_pos (pow_pos hz _) hP)).trans_le h1) (root_nn _)
  have drop : (T-V)*(T+V) = z^(j+1)*z^(j+1)*(P*P)*(1-c j) := by
    rw [show (T-V)*(T+V) = T^2 - V^2 by ring,
      show T^2 = rem w c L j from root_sq (h.rem_nn _),
      show V^2 = rem w c L (j+1) from root_sq (h.rem_nn _),h.drop,
      ← sq,← pow_mul,mul_comm (j+1) 2,pow_mul,← sq P,show P^2 = seq c j from root_sq hp.le]
    rw [show z^2 = w from root_sq h.wp.le]
  obtain ⟨_,ha,hb⟩ := act j hp
  change z*(1-c j) < 1-b j at ha
  change z^(j+1)*(1+root (b j)) ≤ 1+z*root (c j) at hb
  have hm : z^(j+1)*z*(1-c j) < (1+z*root (c j))*(1-root (b j)) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hb hq.le)
    rw [mul_assoc,mul_assoc,show (1+root (b j))*(1-root (b j)) = 1-b j by
      nlinarith [root_sq (h.bnn j)]]
    exact mul_lt_mul_of_pos_left ha (pow_pos hz _)
  rw [seq,root_mul (seq_nn h.bnn j) (h.bnn j)]
  change A*(T-V) < Q-Q*root (b j)
  rw [← mul_one_sub]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hPQ hq.le)
  apply lt_of_mul_lt_mul_right _ hsum.le
  rw [mul_assoc A,drop]
  have aux := mul_lt_mul_of_pos_left hm (show 0 < A*(z^j*P)*P from
    mul_pos (mul_pos hA (mul_pos (pow_pos hz _) hP)) hP)
  have aux' := mul_le_mul_of_nonneg_left hl (mul_pos hP hq).le
  rw [pow_succ] at aux ⊢
  linarith only [aux,aux']

theorem survival (act : Active w c b) : Survival w c b L := by
  let f (j : ℕ) := root (seq b j) - root (1-(1-w)*L 0)*root (rem w c L j)
  have he : f 0 = (1-w)*L 0 := by
    simp only [f,seq,pow_zero,rem,one_mul,root_one]
    rw [← sq,root_sq h.kappa.1.le]
    ring
  have hs (j : ℕ) (hj : 0 < seq c j) : f (j+1) < f j := by
    unfold f
    linarith only [h.strict_drop act hj]
  have hw (j : ℕ) : f (j+1) ≤ f j := by
    rcases (seq_nn h.cnn j).eq_or_lt with e|e
    · have heq := h.drop j
      rw [← e,mul_zero,zero_mul,sub_eq_zero] at heq
      have hle := root_mono (seq_nn h.bnn (j+1)) (show seq b (j+1) ≤ seq b j by
        rw [seq];exact mul_le_of_le_one_right (seq_nn h.bnn j) (h.bl j).le)
      unfold f
      rw [heq]
      linarith only [hle]
    exact (hs j e).le
  intro j hj
  have lt : f j < f 0 := by
    induction j,hj using Nat.le_induction with
    | base => exact hs 0 one_pos
    | succ j _ ih => exact (hw j).trans_lt ih
  rw [he] at lt
  unfold f at lt
  linarith only [lt]

end Tails
end
end CrossUniform.Numeric
