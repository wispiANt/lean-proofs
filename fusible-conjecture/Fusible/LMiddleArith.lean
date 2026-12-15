module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-! Arithmetic, over ℤ.
The gate polynomial is abstract here, `G z = A z² + B z + c`; module `LMiddle`
instantiates it with `PriceLaws.gateH i` (A = A_i, B = B_i, c = 4i+2).
Each lemma takes the two inequalities (15) of a comparison and the numbers
the walk analysis supplies in one case, and derives a contradiction. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_middle

/-- **Comparison in one block**. x' has (P₁, J, T), y' has (Q, J', T₁)
in the same block; δ = 1 for a translated successor; `lift` = 1 when x, x' were
replaced by the two pure cells on L_{i+1} (both prices rise by one). -/
theorem same_block_arith {G : ℤ → ℤ} {A B c i J T J' T1 P1 Q δ lift hx' hx hy' hy j e : ℤ}
    (hG : ∀ z, G z = A * z ^ 2 + B * z + c) (A1 : 1 ≤ A) (BA : -A ≤ B)
    (J0 : 0 ≤ J) (T0 : 0 ≤ T) (l1 : lift ≤ 1) (δ01 : δ = 0 ∨ δ = 1)
    (px : hx' + lift = G P1 + J * (P1 - J - 4) + T)
    (ix : hx - hx' = 2 * A * P1 + A + B + J + δ)
    (py : hy' = G Q + J' * (Q - J' - 4) + T1)
    (iy : 2 * A * Q + A + B + J' ≤ hy - hy')
    (tie : δ = 1 → J' = J → 2 * A * Q + A + B + J' + 1 ≤ hy - hy')
    (JJ : J ≤ J') (depth : T1 + i + 2 ≤ e) (Q6 : 6 ≤ Q)
    (j0 : δ = 0 → j + J ≤ P1 + i) (j1 : δ = 1 → j = i + J + 5 + T)
    (first : hx' - hy' ≤ j - e) (second : hy - hy' < hx - hx') : False := by
  rw [hG] at px
  rw [hG] at py
  have key : J' - J < 2 * A * (P1 - Q) + δ := by linarith
  have d1 : 1 ≤ P1 - Q := by
    by_contra h0
    have h : P1 - Q < 1 := lt_of_not_ge h0
    have hA : A * (P1 - Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rcases δ01 with h0 | h1
    · subst h0; linarith
    · subst h1
      have u : J' = J := le_antisymm (Int.lt_add_one_iff.mp (by linarith)) JJ
      have := tie rfl u
      linarith
  obtain ⟨d, rfl⟩ : ∃ d, P1 = Q + d := ⟨P1 - Q, by ring⟩
  have d1' : 1 ≤ d := by linarith
  have A0 : 0 ≤ A := by linarith
  have J'0 : 0 ≤ J' := by linarith
  have h1 : (J' - J) * (Q - J' - J - 4) ≤ (J' - J) * (Q - 4) := by
    nlinarith [mul_nonneg (sub_nonneg.2 JJ) (by linarith : (0:ℤ) ≤ J' + J)]
  have hAd : 0 ≤ A * d * (d - 1) :=
    mul_nonneg (mul_nonneg A0 (by linarith)) (by linarith)
  have hABd : 0 ≤ (A + B) * d := mul_nonneg (by linarith) (by linarith)
  have hA1d : 0 ≤ (A - 1) * d := mul_nonneg (by linarith) (by linarith)
  rcases δ01 with h0 | h1'
  · subst h0
    have j' := j0 rfl
    have h2 : (J' - J) * (Q - 4) ≤ (2 * A * d - 1) * (Q - 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hJd : 0 ≤ J * d := mul_nonneg J0 (by linarith)
    nlinarith
  · subst h1'
    have j' := j1 rfl
    have h2 : (J' - J) * (Q - 4) ≤ (2 * A * d) * (Q - 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hJd : 0 ≤ J * (d - 1) := mul_nonneg J0 (by linarith)
    nlinarith

/-- **Different blocks**. y' reaches L_{i+1} at precision K
after s ≤ K²/2 steps, price there (Q/2−2)² + H_i(Q) with Q = 2(K−i) ≥ 12. -/
theorem diff_block_arith {G : ℤ → ℤ} {A B c i J T K s P1 δ lift hx' hx hy' hy j e : ℤ}
    (hG : ∀ z, G z = A * z ^ 2 + B * z + c) (Ai : 1 + i + i ^ 2 ≤ A) (BA : -A ≤ B)
    (i0 : 0 ≤ i) (J0 : 0 ≤ J) (T0 : 0 ≤ T) (_s0 : 0 ≤ s) (δ1 : δ ≤ 1) (l1 : lift ≤ 1)
    (e1 : 1 ≤ e) (K6 : i + 6 ≤ K)
    (px : hx' + lift = G P1 + J * (P1 - J - 4) + T)
    (ix : hx - hx' = 2 * A * P1 + A + B + J + δ)
    (JP : 2 * J + T + 6 ≤ P1) (jb : j ≤ P1 + i + 1)
    (py : hy' ≤ s + (K - i - 2) ^ 2 + G (2 * (K - i))) (s2 : 2 * s ≤ K ^ 2)
    (iy : G (2 * (K - i) + 2) - G (2 * (K - i)) ≤ hy - hy')
    (first : hx' - hy' ≤ j - e) (second : hy - hy' < hx - hx') : False := by
  rw [hG] at px
  rw [hG] at py
  rw [hG, hG] at iy
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (K - i) := ⟨_, rfl⟩
  rw [← hQ] at py iy
  have Q12 : 12 ≤ Q := by linarith
  have A1 : 1 ≤ A := by nlinarith [sq_nonneg i]
  rcases lt_or_ge (2 * P1) (3 * Q) with hlt | hge
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ A - 1) (by linarith : (0:ℤ) ≤ 4 * Q + 2 - 2 * P1)]
  · have hJ : 0 ≤ J * (P1 - J - 4) := mul_nonneg J0 (by linarith)
    have h1 : A * (P1 ^ 2 - Q ^ 2) + B * (P1 - Q) ≤ s + (K - i - 2) ^ 2 + P1 + i + 1 := by
      linarith
    have hPQ : 0 ≤ P1 - Q := by linarith
    have h2 : A * (P1 - Q) * (P1 + Q - 1) ≤ A * (P1 ^ 2 - Q ^ 2) + B * (P1 - Q) := by
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ A + B) hPQ]
    have P18 : 18 ≤ P1 := by linarith
    have h8 : 9 * Q ^ 2 ≤ 4 * P1 ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * P1 - 3 * Q)
        (by linarith : (0:ℤ) ≤ 2 * P1 + 3 * Q)]
    have hP : 0 ≤ P1 * (P1 - 18) := mul_nonneg (by linarith) (by linarith)
    have h3 : P1 ^ 2 ≤ 2 * ((P1 - Q) * (P1 + Q - 1)) := by linarith
    have h4 : A * P1 ^ 2 ≤ 2 * (A * (P1 - Q) * (P1 + Q - 1)) := by
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ A)
      linarith
    have hK2 : 2 * (K - i - 2) = Q - 4 := by linarith
    have h5 : 4 * (K - i - 2) ^ 2 ≤ Q ^ 2 := by
      have : 4 * (K - i - 2) ^ 2 = (Q - 4) ^ 2 := by rw [← hK2]; ring
      linarith
    have hK : 2 * K = 2 * i + Q := by linarith
    have h6 : 8 * s ≤ (2 * i + Q) ^ 2 := by
      have : 4 * K ^ 2 = (2 * i + Q) ^ 2 := by rw [← hK]; ring
      linarith
    have h7 : 4 * i * Q ≤ 4 * i ^ 2 + Q ^ 2 := by nlinarith [sq_nonneg (2 * i - Q)]
    have hA : 0 ≤ (A - 1 - i - i ^ 2) * P1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hii : 0 ≤ (i + i ^ 2) * (P1 ^ 2 - 324) :=
      mul_nonneg (add_nonneg i0 (sq_nonneg i)) (by linarith)
    linarith [sq_nonneg i]

/-- **Entering the blocks**. y' is the translate on L_m (price H_m(6)) after
an approach of s ≤ (K−5)(K−2)/2 ≤ m²/2 steps plus one (s = 0 when y' starts there);
x' is not that translate, so after reduction to block m its parameter is P₁ ≥ 7. -/
theorem entry_arith {G : ℤ → ℤ} {A B c m P1 s hx' hy' j e : ℤ}
    (hG : ∀ z, G z = A * z ^ 2 + B * z + c) (Am : 1 + m + m ^ 2 ≤ A) (BA : -A ≤ B)
    (m0 : 0 ≤ m) (P7 : 7 ≤ P1) (s2 : 2 * s ≤ m ^ 2) (e0 : 0 ≤ e)
    (px : G P1 ≤ hx') (py : hy' ≤ s + 1 + G 6) (jb : j ≤ P1 + m + 2)
    (first : hx' - hy' ≤ j - e) : False := by
  rw [hG] at px py
  have A0 : 0 ≤ A := by nlinarith [sq_nonneg m]
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ A + B) (by linarith : (0:ℤ) ≤ P1 - 6),
    mul_nonneg A0 (mul_nonneg (by linarith : (0:ℤ) ≤ P1 - 7) (by linarith : (0:ℤ) ≤ P1 + 5)),
    mul_nonneg (by linarith : (0:ℤ) ≤ A - 1 - m - m ^ 2) (by linarith : (0:ℤ) ≤ P1 + 5),
    mul_nonneg (by nlinarith : (0:ℤ) ≤ m + m ^ 2) (by linarith : (0:ℤ) ≤ P1 + 5 - 12)]

#print axioms same_block_arith
#print axioms diff_block_arith
#print axioms entry_arith

end FusibleNumber.TheoremC.HeightBridge.EB.L_middle
