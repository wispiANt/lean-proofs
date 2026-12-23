module

public import Diamonds.Count
public import Diamonds.Doubling
public import Diamonds.Seventeen

@[expose] public section

/-!
# From a skew conference matrix of order `m` to a tournament of order `4m + 1`
-/

namespace TournamentDiamonds
open Finset Matrix

theorem pm {x : ℚ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with e | e
  · left; linarith
  · right; linarith

/-- The tournament of a sign matrix. -/
def ofSigns {V : Type*} (s : V → V → ℚ) (skew : ∀ i j, s j i = - s i j)
    (sq : ∀ i j, i ≠ j → s i j ^ 2 = 1) : Tournament V where
  arc i j := s i j = 1
  irrefl i h := by have := skew i i; linarith
  oneArc i j ne := by
    rw [skew i j]
    rcases pm (sq i j ne) with a | a <;> rw [a] <;> norm_num

theorem sgn_ofSigns {V : Type*} (s : V → V → ℚ) (skew : ∀ i j, s j i = - s i j)
    (sq : ∀ i j, i ≠ j → s i j ^ 2 = 1) (i j : V) : sgn (ofSigns s skew sq) i j = s i j := by
  by_cases e : i = j
  · subst e
    have := skew i i
    simp only [sgn, (ofSigns s skew sq).irrefl, if_false]; linarith
  · simp only [sgn, ofSigns, skew i j]
    rcases pm (sq i j e) with a | a <;> rw [a] <;> norm_num

/-- Relabel the vertices of a tournament. -/
def relabel {V W : Type*} (T : Tournament W) (e : V ≃ W) : Tournament V where
  arc i j := T.arc (e i) (e j)
  irrefl _ := T.irrefl _
  oneArc _ _ h := T.oneArc _ _ (fun x => h (e.injective x))

theorem Q_relabel {V W : Type*} [Fintype V] [Fintype W] (T : Tournament W) (e : V ≃ W) :
    Q (relabel T e) = Q T := by
  have s : ∀ i j, sgn (relabel T e) i j = sgn T (e i) (e j) := fun i j => rfl
  simp only [Q, s]
  rw [← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  rw [← e.sum_comp]

theorem Q_eq_trace {V : Type*} [Fintype V] (T : Tournament V) (S : Matrix V V ℚ)
    (h : ∀ i j, sgn T i j = S i j) : Q T = trace (S * S * (S * S)) := by
  have sk : ∀ i j, S j i = - S i j := fun i j => by rw [← h, ← h, sgn_skew]
  simp only [Q, h, trace, Matrix.diag_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  have a : (S * S) x y = - ∑ z, S x z * S y z := by
    rw [Matrix.mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun z _ => by rw [sk y z]; ring
  have b : (S * S) y x = - ∑ z, S x z * S y z := by
    rw [Matrix.mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun z _ => by rw [sk x z]; ring
  rw [a, b]; ring

section
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℚ} {x₁ x₂ x₃ : Z → ℚ} {N : ℚ}

/-- The final sign matrix. -/
def Sfin (A : Matrix Z Z ℚ) (x₁ x₂ x₃ : Z → ℚ) (v : Z) : Matrix (Z ⊕ Fin 4) (Z ⊕ Fin 4) ℚ :=
  S0 A x₁ x₂ x₃ + (-2 : ℚ) • E (.inl v) (.inr 0)

theorem Sfin_skew (h : Removed A x₁ x₂ x₃ N) (v : Z) (x y : Z ⊕ Fin 4) :
    Sfin A x₁ x₂ x₃ v y x = - Sfin A x₁ x₂ x₃ v x y := by
  simp only [Sfin, Matrix.add_apply, h.S0_skew x y, E, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.single_apply, smul_eq_mul, and_comm (a := Sum.inl v = y), and_comm (a := Sum.inr 0 = y)]
  ring

theorem bv_sq (h : Removed A x₁ x₂ x₃ N) (i : Z) (l : Fin 4) : bv x₁ x₂ x₃ i l ^ 2 = 1 := by
  rcases pm (h.sq₁ i) with a | a <;> rcases pm (h.sq₂ i) with b | b <;>
    rcases pm (h.sq₃ i) with c | c <;> fin_cases l <;> simp [bv, fv, a, b, c] <;> norm_num

theorem S0_sq (h : Removed A x₁ x₂ x₃ N) (hA : ∀ i j, i ≠ j → A i j ^ 2 = 1) (x y : Z ⊕ Fin 4)
    (ne : x ≠ y) : S0 A x₁ x₂ x₃ x y ^ 2 = 1 := by
  rcases x with i | l <;> rcases y with j | l'
  · exact hA i j (fun e => ne (by rw [e]))
  · exact bv_sq h i l'
  · simp only [S0, fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply, of_apply, neg_sq]
    exact bv_sq h j l
  · have : l ≠ l' := fun e => ne (by rw [e])
    simp only [S0, fromBlocks_apply₂₂]
    fin_cases l <;> fin_cases l' <;> first | exact absurd rfl this | norm_num [Kmat]

theorem Sfin_sq (h : Removed A x₁ x₂ x₃ N) (hA : ∀ i j, i ≠ j → A i j ^ 2 = 1) {v : Z}
    (hv : S0 A x₁ x₂ x₃ (.inl v) (.inr 0) = 1) (x y : Z ⊕ Fin 4) (ne : x ≠ y) :
    Sfin A x₁ x₂ x₃ v x y ^ 2 = 1 := by
  have a := S0_sq h hA x y ne
  have b : S0 A x₁ x₂ x₃ (.inr 0) (.inl v) = -1 := by rw [h.S0_skew, hv]
  simp only [Sfin, Matrix.add_apply, E, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases p : Sum.inl v = x ∧ Sum.inr 0 = y
  · obtain ⟨rfl, rfl⟩ := p; rw [hv]; simp; norm_num
  · by_cases q : Sum.inr 0 = x ∧ Sum.inl v = y
    · obtain ⟨rfl, rfl⟩ := q; rw [b]; simp; norm_num
    · rw [if_neg p, if_neg q]; simpa using a

/-- **The exchange.** The tournament obtained from the remaining vertices, with its number of
diamonds in terms of `g_v`. -/
theorem exchange (h : Removed A x₁ x₂ x₃ N) (hA : ∀ i j, i ≠ j → A i j ^ 2 = 1) {v : Z}
    (v₁ : x₁ v = 1) (v₂ : x₂ v = 1) (v₃ : x₃ v = 1) :
    ∃ T : Tournament (Z ⊕ Fin 4), 96 * (T.diamondCount : ℚ) =
      (N + 4) * N * (N - 1) * (N - 2) - 24 * N - 72 * gv A x₁ x₂ x₃ v := by
  have hv : S0 A x₁ x₂ x₃ (.inl v) (.inr 0) = 1 := by
    simp only [S0, fromBlocks_apply₁₂, of_apply, bv0, fv, v₁, v₂, v₃]; norm_num
  refine ⟨ofSigns _ (Sfin_skew h v) (Sfin_sq h hA hv), ?_⟩
  have o : ord (Z ⊕ Fin 4) = N + 1 := by
    simp only [ord, Fintype.card_sum, Fintype.card_fin]; push_cast; rw [h.card]; ring
  have q := (Q_eq_trace (ofSigns _ (Sfin_skew h v) (Sfin_sq h hA hv)) (Sfin A x₁ x₂ x₃ v)
    (fun i j => sgn_ofSigns _ _ _ i j)).trans (h.trace_final v₁ v₂ v₃)
  rw [diamondCount_eq, o]
  linear_combination (-3) * q

end

theorem count_relabel {V W : Type*} [Fintype V] [Fintype W] (T : Tournament W) (e : V ≃ W) :
    (relabel T e).diamondCount = T.diamondCount := by
  have a := diamondCount_eq (relabel T e)
  rw [Q_relabel, show ord V = ord W by simp only [ord, Fintype.card_congr e], ← diamondCount_eq] at a
  have : ((relabel T e).diamondCount : ℚ) = T.diamondCount := by linarith
  exact_mod_cast this

/-- The sum of the fourfold products in the double of the double. -/
theorem fourfold {H : Type*} [Fintype H] [DecidableEq H] {c : Matrix H H ℤ}
    (hc : IsSkewConference c) {p q : H} (hpq : c p q = 1) :
    ∑ k, dbl (dbl c) (.inl (.inl p)) k * (dbl (dbl c) k (.inl (.inl q)) *
      dbl (dbl c) k (.inr (.inr p)) * dbl (dbl c) k (.inr (.inr q))) =
      8 - 4 * (Fintype.card H : ℤ) := by
  have ne : p ≠ q := by rintro rfl; simp [hc.zero] at hpq
  have hqp : c q p = -1 := by rw [hc.skew', hpq]
  have sq : ∀ i j, i ≠ j → c i j * c i j = 1 := fun i j h => by
    rcases hc.sign i j h with e | e <;> rw [e] <;> rfl
  have b1 : ∀ k, dbl (dbl c) (.inl (.inl p)) (.inl (.inl k)) *
      (dbl (dbl c) (.inl (.inl k)) (.inl (.inl q)) * dbl (dbl c) (.inl (.inl k)) (.inr (.inr p)) *
      dbl (dbl c) (.inl (.inl k)) (.inr (.inr q))) =
      -1 + (if k = p then 1 else 0) + if k = q then 1 else 0 := by
    intro k
    by_cases kp : k = p
    · subst kp; simp [dbl, hc.zero, ne]
    by_cases kq : k = q
    · subst kq; simp [dbl, hc.zero, kp]
    have a := sq k p kp
    have b := sq k q kq
    simp [dbl, kp, kq, hc.skew' k p]
    linear_combination (c k q * c k q) * a + b
  have b2 : ∀ k, dbl (dbl c) (.inl (.inl p)) (.inl (.inr k)) *
      (dbl (dbl c) (.inl (.inr k)) (.inl (.inl q)) * dbl (dbl c) (.inl (.inr k)) (.inr (.inr p)) *
      dbl (dbl c) (.inl (.inr k)) (.inr (.inr q))) = -1 := by
    intro k
    by_cases kp : k = p
    · subst kp; simp [dbl, hc.zero, ne, hpq]
    by_cases kq : k = q
    · subst kq; simp [dbl, hc.zero, kp, ne, hpq, hqp]
    have a := sq k p kp
    have b := sq k q kq
    simp [dbl, kp, kq, Ne.symm kp, hc.skew' k p]
    linear_combination (c k q * c k q) * a + b
  have b3 : ∀ k, dbl (dbl c) (.inl (.inl p)) (.inr (.inl k)) *
      (dbl (dbl c) (.inr (.inl k)) (.inl (.inl q)) * dbl (dbl c) (.inr (.inl k)) (.inr (.inr p)) *
      dbl (dbl c) (.inr (.inl k)) (.inr (.inr q))) =
      -1 + (if k = p then 2 else 0) + if k = q then 2 else 0 := by
    intro k
    by_cases kp : k = p
    · subst kp; simp [dbl, hc.zero, ne, hpq]
    by_cases kq : k = q
    · subst kq; simp [dbl, hc.zero, kp, ne, hpq, hqp]
    have a := sq k p kp
    have b := sq k q kq
    simp [dbl, kp, kq, Ne.symm kp, hc.skew' k p]
    linear_combination (c k q * c k q) * a + b
  have b4 : ∀ k, dbl (dbl c) (.inl (.inl p)) (.inr (.inr k)) *
      (dbl (dbl c) (.inr (.inr k)) (.inl (.inl q)) * dbl (dbl c) (.inr (.inr k)) (.inr (.inr p)) *
      dbl (dbl c) (.inr (.inr k)) (.inr (.inr q))) =
      -1 + (if k = p then 1 else 0) + if k = q then 1 else 0 := by
    intro k
    by_cases kp : k = p
    · subst kp; simp [dbl, hc.zero, ne]
    by_cases kq : k = q
    · subst kq; simp [dbl, hc.zero, kp]
    have a := sq k p kp
    have b := sq k q kq
    simp [dbl, kp, kq, Ne.symm kp, hc.skew' k p]
    linear_combination (c k q * c k q) * a + b
  simp only [Fintype.sum_sum_type, b1, b2, b3, b4, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A skew conference matrix of order `m ≥ 2` gives a tournament of order `4m + 1` with
`(n - 13) / 2` more diamonds than the conjectured maximum.** -/
theorem exists_excess {H : Type*} [Fintype H] [DecidableEq H] {c : Matrix H H ℤ}
    (hc : IsSkewConference c) {m : ℕ} (hm : Fintype.card H = m) (h2 : 2 ≤ m) :
    ∃ T : Tournament (Fin (4 * m + 1)), (T.diamondCount : ℚ) =
      conjecturedMax (4 * m + 1) + (((4 * m + 1 : ℕ) : ℚ) - 13) / 2 := by
  obtain ⟨p, q, hpq⟩ : ∃ p q, c p q = 1 := by
    obtain ⟨a, b, ab⟩ := Fintype.exists_pair_of_one_lt_card (α := H) (by omega)
    rcases hc.sign a b ab with e | e
    · exact ⟨a, b, e⟩
    · exact ⟨b, a, by rw [hc.skew', e]; rfl⟩
  have ne : p ≠ q := by rintro rfl; simp [hc.zero] at hpq
  have hqp : c q p = -1 := by rw [hc.skew', hpq]
  have hC := hc.dbl.dbl
  have r := removed hC (d₁ := .inl (.inl q)) (d₂ := .inr (.inr p)) (d₃ := .inr (.inr q))
    (by simp [dbl, hqp, ne.symm]) (by simp [dbl, hc.zero]) (by simp [dbl, hpq])
  let v : Rest (Sum.inl (Sum.inl q) : (H ⊕ H) ⊕ (H ⊕ H)) (.inr (.inr p)) (.inr (.inr q)) :=
    ⟨.inl (.inl p), by simp [ne]⟩
  obtain ⟨T, hT⟩ := exchange r (fun i j h => hC.sq' (fun e => h (Subtype.ext e))) (v := v)
    (by simp [v, dbl, hpq]) (by simp [v, dbl, hc.zero]) (by simp [v, dbl, hpq, ne])
  have G := sum_rest (d₁ := (Sum.inl (Sum.inl q) : (H ⊕ H) ⊕ (H ⊕ H))) (d₂ := .inr (.inr p))
    (d₃ := .inr (.inr q)) (by simp) (by simp) (by simp [ne])
    (fun k => ((dbl (dbl c) (.inl (.inl p)) k * (dbl (dbl c) k (.inl (.inl q)) *
      dbl (dbl c) k (.inr (.inr p)) * dbl (dbl c) k (.inr (.inr q))) : ℤ) : ℚ))
  have F := congrArg (Int.cast (R := ℚ)) (fourfold hc hpq)
  rw [Int.cast_sum] at F
  rw [F, hC.zero, hC.zero, hC.zero, hm] at G
  have cN : Fintype.card ((H ⊕ H) ⊕ (H ⊕ H)) = 4 * m := by simp only [Fintype.card_sum, hm]; omega
  have cV : Fintype.card (Rest (Sum.inl (Sum.inl q) : (H ⊕ H) ⊕ (H ⊕ H)) (.inr (.inr p))
      (.inr (.inr q)) ⊕ Fin 4) = 4 * m + 1 := by
    have := r.card
    rw [cN] at this
    have e : ((Fintype.card (Rest (Sum.inl (Sum.inl q) : (H ⊕ H) ⊕ (H ⊕ H)) (.inr (.inr p))
      (.inr (.inr q)) ⊕ Fin 4) : ℕ) : ℚ) = ((4 * m + 1 : ℕ) : ℚ) := by
      rw [Fintype.card_sum, Fintype.card_fin]; push_cast at this ⊢; rw [this]; ring
    exact_mod_cast e
  refine ⟨relabel T (Fintype.equivFinOfCardEq cV).symm, ?_⟩
  rw [count_relabel]
  have g : gv (fun i j : Rest (Sum.inl (Sum.inl q) : (H ⊕ H) ⊕ (H ⊕ H)) (.inr (.inr p))
      (.inr (.inr q)) => (dbl (dbl c) i j : ℚ)) (fun i => (dbl (dbl c) i (.inl (.inl q)) : ℚ))
      (fun i => (dbl (dbl c) i (.inr (.inr p)) : ℚ))
      (fun i => (dbl (dbl c) i (.inr (.inr q)) : ℚ)) v = 8 - 4 * m := by
    refine Eq.trans ?_ (G.trans (by push_cast; ring))
    simp only [gv, fv, v]
    exact sum_congr rfl fun k _ => by push_cast; ring
  rw [g, cN] at hT
  simp only [conjecturedMax]
  push_cast at hT ⊢
  linear_combination hT / 96

/-- Skew conference matrices of order `2 ^ k`, by doubling. -/
theorem exists_conference (k : ℕ) (hk : 1 ≤ k) : ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
    (c : Matrix H H ℤ), IsSkewConference c ∧ Fintype.card H = 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨Fin 2, inferInstance, inferInstance, !![0, 1; -1, 0], ⟨by decide, ?_, by decide, by decide⟩, rfl⟩
    intro i j _; fin_cases i <;> fin_cases j <;> simp_all
  | succ k _ ih =>
    obtain ⟨H, _, _, c, hc, e⟩ := ih
    exact ⟨H ⊕ H, inferInstance, inferInstance, dbl c, hc.dbl, by
      rw [Fintype.card_sum, e]; ring⟩

/-- The orders `17, 33, 65, 129, ...`. -/
theorem exists_powers (k : ℕ) (hk : 4 ≤ k) : ∃ T : Tournament (Fin (2 ^ k + 1)),
    (T.diamondCount : ℚ) = conjecturedMax (2 ^ k + 1) + (2 ^ (k - 1) - 6) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨H, _, _, c, hc, e⟩ := exists_conference j (by omega)
  have h2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := exists_excess hc e h2
  rw [show 4 * 2 ^ j + 1 = 2 ^ (j + 2) + 1 by ring] at h
  obtain ⟨T, hT⟩ := h
  refine ⟨T, ?_⟩
  rw [hT, show j + 2 - 1 = j + 1 by omega]
  push_cast; ring

theorem fails_beyond (N : ℕ) : ∃ n, N ≤ n ∧ n % 4 = 1 ∧ ∃ T : Tournament (Fin n),
    conjecturedMax n < T.diamondCount := by
  obtain ⟨T, hT⟩ := exists_powers (N + 4) (by omega)
  refine ⟨2 ^ (N + 4) + 1, ?_, ?_, T, ?_⟩
  · have := Nat.lt_two_pow_self (n := N + 4); omega
  · have : 2 ^ (N + 4) = 4 * 2 ^ (N + 2) := by ring
    omega
  · rw [hT]
    have : (2 : ℚ) ^ 3 ≤ 2 ^ (N + 4 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

end TournamentDiamonds
