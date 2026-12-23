module

public import YS.Duality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Finite random laws and the rounding argument

A finite random law is a finite mixture of finitely supported laws on `[0, 1)`. Independent
potentials with such a law round a fractional cover. -/

namespace YusterSharp

open Finset
open scoped Classical

/-- `P(φ' - φ ≤ e)` for two independent samples of the law `p` on the points `φ s`. -/
noncomputable def lowProb {S : Type} [Fintype S] (φ p : S → ℝ) (e : ℝ) : ℝ :=
  ∑ s, ∑ t, p s * p t * if φ t - φ s ≤ e then 1 else 0

lemma lowProb_nonneg {S : Type} [Fintype S] (φ : S → ℝ) {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (e : ℝ) :
    0 ≤ lowProb φ p e :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (by split_ifs <;> norm_num)

/-- `c` is admissible for a finite mixture of finitely supported laws on `[0, 1)`. -/
def AdmFin (c : ℝ) : Prop :=
  ∃ (I S : Type) (_ : Fintype I) (_ : Fintype S) (q : I → ℝ) (p : I → S → ℝ) (φ : S → ℝ),
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ i s, 0 ≤ p i s) ∧ (∀ i, ∑ s, p i s = 1) ∧
    (∀ s, φ s ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ e : ℝ, -1 ≤ e → ∑ i, q i * lowProb φ (p i) e ≤ c * (1 + e)

lemma exists_le_of_avg {J : Type*} [Fintype J] {q c : J → ℝ} (h0 : ∀ j, 0 ≤ q j)
    (h1 : ∑ j, q j = 1) {B : ℝ} (h : ∑ j, q j * c j ≤ B) : ∃ j, c j ≤ B := by
  by_contra hcon
  push Not at hcon
  have h2 : ∑ j, q j * (c j - B) ≤ 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1]; linarith
  have h3 : ∀ j, 0 ≤ q j * (c j - B) := fun j => mul_nonneg (h0 j) (by linarith [hcon j])
  have h4 := (sum_eq_zero_iff_of_nonneg fun j _ => h3 j).1 (h2.antisymm (sum_nonneg fun j _ => h3 j))
  have h5 : ∑ j, q j = 0 := sum_eq_zero fun j hj =>
    (mul_eq_zero.1 (h4 j hj)).resolve_right (by linarith [hcon j])
  linarith

section
variable {V S : Type} [Fintype V] [Fintype S] {p : S → ℝ}

lemma sum_prod_eq (F : V → S → ℝ) : ∑ f : V → S, ∏ z, F z (f z) = ∏ z, ∑ s, F z s := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Two coordinates of a product law. -/
lemma marginal (h1 : ∑ s, p s = 1) {u v : V} (huv : u ≠ v) (g : S → S → ℝ) :
    ∑ f : V → S, (∏ z, p (f z)) * g (f u) (f v) = ∑ s, ∑ t, p s * p t * g s t := by
  have key : ∀ a b, ∑ f : V → S, (∏ z, p (f z)) * ((if f u = a then 1 else 0) *
      if f v = b then 1 else 0) = p a * p b := by
    intro a b
    let F : V → S → ℝ := fun z s => p s *
      ((if z = u then if s = a then 1 else 0 else 1) * if z = v then if s = b then 1 else 0 else 1)
    have h2 : ∏ z, ∑ s, F z s = p a * p b := by
      rw [Fintype.prod_eq_mul u v huv]
      · simp only [F, huv, huv.symm, ite_true, ite_false, mul_one, mul_ite, mul_zero,
          sum_ite_eq', mem_univ]
      · rintro z ⟨hu, hv⟩
        simp only [F, hu, hv, ite_false, mul_one, h1]
    rw [← h2, ← sum_prod_eq F]
    refine sum_congr rfl fun f _ => ?_
    simp only [F]
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    simp only [prod_ite_eq', mem_univ, ite_true]
  calc _ = ∑ f : V → S, ∑ a, ∑ b, g a b * ((∏ z, p (f z)) * ((if f u = a then 1 else 0) *
        if f v = b then 1 else 0)) := by
        refine sum_congr rfl fun f _ => ?_
        rw [sum_eq_single (f u) (fun a _ h => sum_eq_zero fun b _ => by simp [Ne.symm h]) (by simp),
          sum_eq_single (f v) (fun b _ h => by simp [Ne.symm h]) (by simp)]
        simp [mul_comm]
    _ = ∑ a, ∑ b, g a b * ∑ f : V → S, ((∏ z, p (f z)) * ((if f u = a then 1 else 0) *
        if f v = b then 1 else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [key]; ring

end

lemma finRotate_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro h
  have h2 := congrArg Fin.val h
  by_cases hi : i = Fin.last k
  · subst hi
    rw [finRotate_last] at h2
    simp only [Fin.val_zero, Fin.val_last] at h2
    omega
  · rw [coe_finRotate_of_ne_last hi] at h2
    omega

namespace MultiDigraph

variable {V A : Type} [Fintype V] [Fintype A] (G : MultiDigraph V A) {k : ℕ} {w : A → ℝ}

omit [Fintype V] in
/-- Arcs whose potential difference exceeds the excess form no `k`-cycle. -/
lemma isCover_of_potential (hk : 2 ≤ k) {x : A → ℝ} (hx : G.IsFracCover k x) (ψ : V → ℝ) :
    G.IsCover k (univ.filter fun a => G.src a ≠ G.tgt a ∧
      ψ (G.tgt a) - ψ (G.src a) ≤ k * x a - 1) := by
  intro e he
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, k * x (e i) - 1 < ψ (G.src (e (finRotate k i))) - ψ (G.src (e i)) := by
    intro i
    by_contra h
    rw [← he.2 i, not_lt] at h
    refine hcon i (mem_filter.2 ⟨mem_univ _, fun h2 => ?_, h⟩)
    rw [he.2 i] at h2
    exact finRotate_ne hk i (he.1 h2).symm
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have h2 := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => h1 i
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp (finRotate k) fun i => ψ (G.src (e i)),
    sub_self, ← mul_sum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (hx.2 e he) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

/-- The rounding argument. -/
theorem round {c : ℝ} (hc : AdmFin c) (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) {x : A → ℝ}
    (hx : G.IsFracCover k x) :
    ∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a ≤ c * k * ∑ a, w a * x a := by
  obtain ⟨I, S, _, _, q, p, φ, hq0, hq1, hp0, hp1, -, h⟩ := hc
  let cost : (V → S) → ℝ := fun f => ∑ a ∈ univ.filter (fun a => G.src a ≠ G.tgt a ∧
      φ (f (G.tgt a)) - φ (f (G.src a)) ≤ k * x a - 1), w a
  have hc0 : 0 ≤ c := by
    have := h 0 (by norm_num)
    have h2 : 0 ≤ ∑ i, q i * lowProb φ (p i) 0 := sum_nonneg fun i _ => mul_nonneg (hq0 i)
      (sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hp0 _ _) (hp0 _ _))
        (by split_ifs <;> norm_num))
    linarith
  have h2 : ∀ i, ∑ f : V → S, (∏ z, p i (f z)) * cost f ≤
      ∑ a, w a * lowProb φ (p i) (k * x a - 1) := by
    intro i
    simp only [cost, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : G.src a = G.tgt a
    · simp only [ha, ne_eq, not_true, false_and, ite_false, mul_zero, sum_const_zero]
      exact mul_nonneg (hw a) (sum_nonneg fun s _ => sum_nonneg fun t _ =>
        mul_nonneg (mul_nonneg (hp0 _ _) (hp0 _ _)) (by split_ifs <;> norm_num))
    · rw [lowProb, ← marginal (hp1 i) ha fun s t => if φ t - φ s ≤ k * x a - 1 then 1 else 0,
        mul_sum]
      refine (sum_congr rfl fun f _ => ?_).le
      by_cases h3 : φ (f (G.tgt a)) - φ (f (G.src a)) ≤ k * x a - 1
      · simp [ha, mul_comm]
      · simp [h3]
  have h3 : ∑ i, q i * ∑ f : V → S, (∏ z, p i (f z)) * cost f ≤ c * k * ∑ a, w a * x a := by
    calc _ ≤ ∑ i, q i * ∑ a, w a * lowProb φ (p i) (k * x a - 1) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hq0 i)
      _ = ∑ a, w a * ∑ i, q i * lowProb φ (p i) (k * x a - 1) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
      _ ≤ ∑ a, w a * (c * (1 + (k * x a - 1))) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _ ?_) (hw a)
          have := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (hx.1 a)
          linarith
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  obtain ⟨i, hi⟩ := exists_le_of_avg hq0 hq1 h3
  obtain ⟨f, hf⟩ := exists_le_of_avg (fun f => prod_nonneg fun z _ => hp0 i (f z))
    (by rw [sum_prod_eq fun _ => p i, prod_congr rfl fun _ _ => hp1 i, prod_const_one]) hi
  exact ⟨_, G.isCover_of_potential hk hx fun v => φ (f v), hf⟩

end MultiDigraph

end YusterSharp
