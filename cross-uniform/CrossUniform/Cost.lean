module

public import CrossUniform.Survival

@[expose] public section

namespace CrossUniform.Numeric
noncomputable section
variable {w : ℝ} {c b L U : ℕ → ℝ} {a : ℝ}

/-- Affine gap for normalized tails, with C the central cumulative count divided by D.
The product argument caps the smaller family size at the central cumulative count, then divides by D to get a. -/
def gap (w C a : ℝ) (E F : ℝ) :=
  ((1-w)*C^2 + (1-(1-w)*C)*a) * ((1-w)*a+E) - a*F

def left (w : ℝ) (L : ℕ → ℝ) (j : ℕ) := w^j-(1-w)*L j
def right (w C : ℝ) (U : ℕ → ℝ) (j : ℕ) :=
  w^j*(1-(1-w)*C+(1-w)*U j)

namespace Tails
variable (h : Tails w c b L U)
include h

theorem input (sur : Survival w c b L) (ha : 0 < a) (j : ℕ) :
    0 ≤ gap w (L 0) a (rem w c L j) (seq b j) ∧
    (gap w (L 0) a (rem w c L j) (seq b j) = 0 → a = L 0 ∧ j = 0) := by
  let C := L 0
  let k := 1-(1-w)*C
  let T := rem w c L j
  have hk : 0 < k := h.kappa.1
  have ht : 0 ≤ T := h.rem_nn j
  have hw := sub_pos.mpr h.wl
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.low_zero
  by_cases e : j = 0
  · subst j
    have eq : gap w (L 0) a (rem w c L 0) (seq b 0) = (1-w)*k*(L 0-a)^2 := by
      simp only [gap,rem,seq,pow_zero,one_mul,k,C]
      ring
    rw [eq]
    have hp := mul_pos hw hk
    refine ⟨mul_nonneg hp.le (sq_nonneg _),fun hh => ⟨?_,rfl⟩⟩
    have := (mul_eq_zero.mp hh).resolve_left hp.ne'
    nlinarith
  have he : gap w C a T (seq b j) = (1-w)*(C*root T-a*root k)^2 +
      a*(((1-w)*C+root k * root T)^2-seq b j) := by
    unfold gap
    have h1 := root_sq hk.le
    have h2 := root_sq ht
    unfold k at *
    linarith only [congrArg (fun z => z*(1-w)*a^2) h1,
      congrArg (fun z => z*a*T) h1,congrArg (fun z => z*(1-w)*C^2) h2,
      congrArg (fun z => z*a*root (1-(1-w)*C)^2) h2]
  have hsur : root (seq b j) < (1-w)*C+root k*root T := sur j (Nat.pos_of_ne_zero e)
  have hl := pow_lt_pow_left₀ hsur (root_nn _) (by decide : (2:ℕ) ≠ 0)
  rw [root_sq (seq_nn h.bnn _)] at hl
  have hp := add_pos_of_nonneg_of_pos (mul_nonneg hw.le (sq_nonneg (C*root T-a*root k)))
    (mul_pos ha (sub_pos.mpr hl))
  exact ⟨hp.le.trans he.ge,fun hh => (hp.ne' (he.symm.trans hh)).elim⟩

theorem recur (a : ℝ) (j : ℕ) :
    gap w (L 0) a (left w L (j+1)) (right w (L 0) U (j+1)) =
      w*gap w (L 0) a (left w L j) (right w (L 0) U j) +
      (1-w)*gap w (L 0) a (rem w c L j) (seq b j) := by
  have e1 : left w L (j+1) = w*left w L j + (1-w)*rem w c L j := by
    unfold left rem
    rw [pow_succ]
    linarith only [congrArg (fun z => z*(1-w)) (h.low j)]
  have e2 : right w (L 0) U (j+1) = w*right w (L 0) U j + (1-w)*seq b j := by
    unfold right
    have he := h.high j
    rw [pow_succ] at he ⊢
    linarith only [congrArg (fun z => z*(1-w)) he]
  rw [e1,e2]
  unfold gap
  ring

def negCost (w a : ℝ) (L U : ℕ → ℝ) (j : ℕ) :=
  w^j*((L 0)^2 - a*U j) - ((1-w)*(L 0)^2 + (1-(1-w)*L 0)*a)*(L j-a)

theorem negative (sur : Survival w c b L) (ha : 0 < a) (j : ℕ) :
    0 ≤ negCost w a L U j ∧ (negCost w a L U j = 0 → a = L 0 ∧ j ≤ 1) := by
  let G (j : ℕ) := gap w (L 0) a (left w L j) (right w (L 0) U j)
  have main (i : ℕ) : 0 ≤ G i ∧ (G i = 0 → a = L 0 ∧ i ≤ 1) := by
    induction i with
    | zero =>
      have eq : G 0 = gap w (L 0) a (rem w c L 0) (seq b 0) := by
        simp only [G,left,right,rem,seq,pow_zero,one_mul,← h.zero]
        unfold gap;ring
      rw [eq]
      exact ⟨(h.input sur ha 0).1, fun e => ⟨((h.input sur ha 0).2 e).1,by omega⟩⟩
    | succ i ih =>
      have eg : G (i+1) = _ := h.recur a i
      obtain ⟨hi,he⟩ := h.input sur ha i
      have hp := mul_nonneg h.wp.le ih.1
      have hq := mul_nonneg (sub_nonneg.mpr h.wl.le) hi
      change 0 ≤ G (i+1) ∧ _
      refine ⟨(add_nonneg hp hq).trans eg.ge,fun eq => ?_⟩
      have aux := he ((mul_eq_zero.mp (show (1-w)*gap w (L 0) a (rem w c L i) (seq b i) = 0 by
        unfold G at hp eq; rw [h.recur] at eq;linarith only [eq,hp,hq])).resolve_left (sub_pos.mpr h.wl).ne')
      exact ⟨aux.1,by omega⟩
  have eq : G j = (1-w)*negCost w a L U j := by
    unfold G gap left right negCost
    ring
  obtain ⟨hu,hv⟩ := main j
  rw [eq] at hu hv
  exact ⟨nonneg_of_mul_nonneg_right hu (sub_pos.mpr h.wl),fun e => hv (by rw [e,mul_zero])⟩

theorem right_le (j : ℕ) : right w (L 0) U j ≤ 1 := by
  induction j with
  | zero => simp [right,← h.zero]
  | succ j ih =>
    have eq : right w (L 0) U (j+1) = w*right w (L 0) U j + (1-w)*seq b j := by
      unfold right
      have he := h.high j
      rw [pow_succ] at he ⊢
      linarith only [congrArg (fun z => z*(1-w)) he]
    have hl := seq_le_one h.bnn (fun i => (h.bl i).le) j
    linarith only [eq,mul_le_mul_of_nonneg_left ih h.wp.le,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.wl.le)]

def posCost (w a : ℝ) (L U : ℕ → ℝ) (j : ℕ) :=
  (L 0)^2-a*L j-w^j*((1-w)*(L 0)^2+(1-(1-w)*L 0)*a)*(U j-a)

theorem positive (sur : Survival w c b L) (ha : 0 < a) (hle : a ≤ L 0) (j : ℕ) :
    0 ≤ posCost w a L U j ∧ (posCost w a L U j = 0 → a = L 0 ∧ j ≤ 1) := by
  let C := L 0
  let k := 1-(1-w)*C
  have hc : 0 < C := ha.trans_le hle
  have hk : 0 < k := h.kappa.1
  have eq : C*posCost w a L U j = a*negCost w C L U j +
      C*(C-a)*(C*(1-right w C U j)+w^j*k*(C-a)) := by
    unfold C k right negCost posCost
    ring
  obtain ⟨hn,he⟩ := h.negative sur hc j
  have h1 := mul_nonneg ha.le hn
  have h2 := mul_nonneg hc.le (sub_nonneg.mpr (h.right_le j))
  have h3 := mul_pos (pow_pos h.wp j) hk
  rcases hle.eq_or_lt with e|e
  · subst a
    have eq' : posCost w (L 0) L U j = negCost w (L 0) L U j := by
      unfold posCost negCost;ring
    rw [eq']
    exact ⟨hn,he⟩
  · have hh := sub_pos.mpr e
    have hp := add_pos_of_nonneg_of_pos h1
      (mul_pos (mul_pos hc hh) (add_pos_of_nonneg_of_pos h2 (mul_pos h3 hh)))
    have ht := pos_of_mul_pos_right (hp.trans_eq eq.symm) hc.le
    exact ⟨ht.le,fun hz => (ht.ne' hz).elim⟩

end Tails
end
end CrossUniform.Numeric
