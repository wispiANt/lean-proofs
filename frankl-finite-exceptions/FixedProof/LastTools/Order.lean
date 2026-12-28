module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.LastTools.Doob
public import Joined.LastTools.Moments
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Uniform orders and their prefixes (Lemma 17 (c))

An order of the labels `α` is a bijection `e : α ≃ Fin |α|`, `e x` is the position of `x`.
-/

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type*} [Fintype α]

/-- Orders of the labels. -/
abbrev Ord (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

/-- The first `i` labels of the order `e`. -/
noncomputable def pre (e : Ord α) (i : ℕ) : Finset α := univ.filter fun x => (e x : ℕ) < i

lemma mem_pre {e : Ord α} {i : ℕ} {x : α} : x ∈ pre e i ↔ (e x : ℕ) < i := by simp [pre]

lemma pre_mono (e : Ord α) {i j : ℕ} (h : i ≤ j) : pre e i ⊆ pre e j := fun x hx =>
  mem_pre.2 ((mem_pre.1 hx).trans_le h)

lemma pre_succ (e : Ord α) {i : ℕ} (hi : i < Fintype.card α) :
    pre e (i + 1) = insert (e.symm ⟨i, hi⟩) (pre e i) := by
  ext x
  rw [mem_insert, mem_pre, mem_pre, Equiv.eq_symm_apply, Fin.ext_iff]
  simp only
  omega

lemma notMem_pre (e : Ord α) {i : ℕ} (hi : i < Fintype.card α) : e.symm ⟨i, hi⟩ ∉ pre e i := by
  simp [mem_pre]

lemma card_pre (e : Ord α) {i : ℕ} (hi : i ≤ Fintype.card α) : (pre e i).card = i := by
  induction i with
  | zero => simp [pre]
  | succ i ih => rw [pre_succ e hi, card_insert_of_notMem (notMem_pre e hi), ih (by omega)]

/-- Every `i`-set is a prefix of the same number of orders. -/
lemma card_fiber {i : ℕ} {X Y : Finset α} (hX : X.card = i) (hY : Y.card = i) :
    (univ.filter fun e : Ord α => pre e i = X).card =
      (univ.filter fun e : Ord α => pre e i = Y).card := by
  let e0 : {x // x ∈ X} ≃ {x // x ∈ Y} := Finset.equivOfCardEq (hX.trans hY.symm)
  let σ : Equiv.Perm α := e0.extendSubtype
  have h1 : ∀ x, x ∈ X ↔ σ x ∈ Y := fun x =>
    ⟨fun h => e0.extendSubtype_mem x h, fun h => by
      by_contra hx; exact e0.extendSubtype_not_mem x hx h⟩
  refine card_bij' (fun e _ => σ.symm.trans e) (fun e _ => σ.trans e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    ext y
    rw [mem_pre, Equiv.trans_apply, ← mem_pre, he, h1, Equiv.apply_symm_apply]
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    ext y
    rw [mem_pre, Equiv.trans_apply, ← mem_pre, he, h1]
  · intro e _; ext x; simp
  · intro e _; ext x; simp

/-- A prefix of a uniform order is a uniform set. -/
theorem expect_pre {i : ℕ} (hi : i ≤ Fintype.card α) (f : Finset α → ℝ) :
    𝔼 e : Ord α, f (pre e i) = smean univ i f := by
  obtain ⟨X₀, _, hX₀⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := i) (by simpa using hi)
  set m := (univ.filter fun e : Ord α => pre e i = X₀).card with hm
  have h : ∀ g : Finset α → ℝ, ∑ e : Ord α, g (pre e i) =
      m * ∑ X ∈ (univ : Finset α).powersetCard i, g X := by
    intro g
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset α).powersetCard i)
      (g := fun e : Ord α => pre e i) fun e _ => mem_powersetCard.2 ⟨subset_univ _, card_pre e hi⟩,
      mul_sum]
    refine sum_congr rfl fun X hX => ?_
    rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul,
      card_fiber (mem_powersetCard.1 hX).2 hX₀]
  have : Nonempty (Ord α) := ⟨Fintype.equivFin α⟩
  have h1 := h fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card_powersetCard] at h1
  have h0 : (0 : ℝ) < Fintype.card (Ord α) := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < ((Fintype.card α).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h3 : (0 : ℝ) < m := by
    rcases (Nat.cast_nonneg m : (0 : ℝ) ≤ m).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1; linarith
    · exact h
  rw [Fintype.expect_eq_sum_div_card, h, smean_eq, h1, card_univ, mul_div_mul_left _ _ h3.ne']

/-- Orders with the same first `l` labels in the same positions. -/
def ordS (α : Type*) [Fintype α] (l : ℕ) : Setoid (Ord α) where
  r e e' := ∀ x, ((e x : ℕ) < l ∨ (e' x : ℕ) < l) → e x = e' x
  iseqv := by
    refine ⟨fun _ _ _ => rfl, fun h x hx => (h x hx.symm).symm, fun {e e' e''} h h' x hx => ?_⟩
    rcases hx with hx | hx
    · have h1 := h x (Or.inl hx)
      exact h1.trans (h' x (Or.inl (h1 ▸ hx)))
    · have h1 := h' x (Or.inr hx)
      exact (h x (Or.inr (h1 ▸ hx))).trans h1

lemma ordS_iff {l : ℕ} {e e' : Ord α} :
    ordS α l e e' ↔ ∀ x, ((e x : ℕ) < l ∨ (e' x : ℕ) < l) → e x = e' x := Iff.rfl

lemma ordS_anti : Antitone (ordS α) := fun _ _ h _ _ h' x hx =>
  h' x (hx.imp (fun a => a.trans_le h) fun a => a.trans_le h)

lemma pre_congr {l : ℕ} {e e' : Ord α} (h : ordS α l e e') : pre e l = pre e' l := by
  ext x
  rw [mem_pre, mem_pre]
  exact ⟨fun hx => ordS_iff.1 h x (Or.inl hx) ▸ hx, fun hx => ordS_iff.1 h x (Or.inr hx) ▸ hx⟩

/-- Given the first `l` labels, the next one is uniform among the others. -/
lemma sum_next {c : α → ℝ} (hc : ∑ x, c x = 0) {l : ℕ} (hl : l < Fintype.card α) (e₀ : Ord α) :
    ((Fintype.card α : ℝ) - l) * ∑ e with ordS α l e e₀, c (e.symm ⟨l, hl⟩) =
      -∑ e with ordS α l e e₀, ∑ x ∈ pre e l, c x := by
  have h1 : ∀ j : Fin (Fintype.card α), l ≤ j →
      ∑ e with ordS α l e e₀, c (e.symm j) = ∑ e with ordS α l e e₀, c (e.symm ⟨l, hl⟩) := by
    intro j hj
    have hsw : ∀ e : Ord α, ordS α l e e₀ → ordS α l (e.trans (Equiv.swap ⟨l, hl⟩ j)) e₀ := by
      intro e he x hx
      have hfix : ∀ i : Fin (Fintype.card α), (i : ℕ) < l → Equiv.swap ⟨l, hl⟩ j i = i := fun i hi =>
        Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at hi) (by rintro rfl; omega)
      rw [Equiv.trans_apply] at hx ⊢
      have hx' : (e x : ℕ) < l := by
        rcases hx with hx | hx
        · by_contra h
          have h2 : l ≤ ((Equiv.swap ⟨l, hl⟩ j (e x) : Fin _) : ℕ) := by
            rw [Equiv.swap_apply_def]
            split_ifs
            · exact hj
            · exact le_rfl
            · omega
          omega
        · rw [ordS_iff.1 he x (Or.inr hx)]; exact hx
      rw [hfix _ hx']
      exact he x (Or.inl hx')
    refine sum_nbij' (fun e => e.trans (Equiv.swap ⟨l, hl⟩ j))
      (fun e => e.trans (Equiv.swap ⟨l, hl⟩ j)) ?_ ?_ ?_ ?_ ?_
    · intro e he
      exact mem_filter.2 ⟨mem_univ _, hsw e (mem_filter.1 he).2⟩
    · intro e he
      exact mem_filter.2 ⟨mem_univ _, hsw e (mem_filter.1 he).2⟩
    · intro e _; ext x; simp
    · intro e _; ext x; simp
    · intro e _; simp
  have h2 : ∑ j ∈ univ.filter (fun j : Fin (Fintype.card α) => l ≤ (j : ℕ)),
      ∑ e with ordS α l e e₀, c (e.symm j) =
      ((Fintype.card α : ℝ) - l) * ∑ e with ordS α l e e₀, c (e.symm ⟨l, hl⟩) := by
    rw [sum_congr rfl fun j hj => h1 j (mem_filter.1 hj).2, sum_const, nsmul_eq_mul]
    congr 1
    have h3 : (univ.filter fun j : Fin (Fintype.card α) => l ≤ (j : ℕ)).card =
        Fintype.card α - l := by
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card α))))
        (fun j => (j : ℕ) < l)
      have h5 : (univ.filter fun j : Fin (Fintype.card α) => (j : ℕ) < l).card = l := by
        have := card_pre (Fintype.equivFin α) hl.le
        refine Eq.trans ?_ this
        exact (card_equiv (Fintype.equivFin α) fun x => by simp [mem_pre]).symm
      simp only [not_lt, card_univ, Fintype.card_fin] at h4
      omega
    rw [h3, Nat.cast_sub hl.le]
  rw [← h2, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h3 : ∑ j ∈ univ.filter (fun j : Fin (Fintype.card α) => l ≤ (j : ℕ)), c (e.symm j) =
      ∑ x with ¬ (e x : ℕ) < l, c x :=
    sum_nbij' (fun j => e.symm j) (fun x => e x) (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [h3, eq_neg_iff_add_eq_zero, add_comm, pre, sum_filter_add_sum_filter_not, hc]

/-- **Lemma 17 (c)**, reduction of the maximum over prefixes to the last prefix. `q` is a lower bound for `1 - i/|α|`. -/
theorem expect_max_prefix {c : α → ℝ} (hc : ∑ x, c x = 0) {q : ℝ} (hq : 0 < q) {i : ℕ}
    (hi : (i : ℝ) ≤ (1 - q) * Fintype.card α) {s : ℝ} (hs : 2 ≤ s) :
    𝔼 e : Ord α, runMax (fun l e => |∑ x ∈ pre e l, c x|) i e ^ s ≤
      (2 / q) ^ s * smean univ i (fun X => |∑ x ∈ X, c x| ^ s) := by
  set n : ℝ := (Fintype.card α : ℝ) with hn
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hs0 : 0 < s := by linarith
  have hCn : 0 ≤ (2 / q) ^ s := Real.rpow_nonneg (by positivity) _
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have h1 : ∀ e : Ord α, runMax (fun l e => |∑ x ∈ pre e l, c x|) 0 e ^ s = 0 := fun e => by
      rw [runMax_zero]; simp [pre, Real.zero_rpow hs0.ne']
    rw [expect_congr rfl fun e _ => h1 e, expect_const_zero]
    exact mul_nonneg hCn (smean_nonneg fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hipos
  have hnpos : 0 < n := by
    rcases hn0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hi; linarith
    · exact h
  have hin : (i : ℝ) < n := by nlinarith
  have hin' : i < Fintype.card α := by rw [hn] at hin; exact_mod_cast hin
  have hqn : q * n ≤ n - i := by linarith
  set Y : ℕ → Ord α → ℝ := fun l e => |∑ x ∈ pre e l, c x| / (n - l) with hY
  have hsub : IsSubmart (fun _ => (1 : ℝ)) (ordS α) Y i := by
    refine ⟨fun a b h _ => ordS_anti h, fun l _ e e' h => by simp only [hY, pre_congr h],
      fun l hl e₀ => ?_⟩
    have hl' : l < Fintype.card α := by omega
    have hln : (l : ℝ) + 1 ≤ i := by exact_mod_cast hl
    have hd : 0 < n - (l + 1) := by linarith
    have hd' : 0 < n - l := by linarith
    have h1 := sum_next hc hl' e₀
    set B := univ.filter fun e : Ord α => ordS α l e e₀ with hB
    have h2 : ∑ e ∈ B, ∑ x ∈ pre e (l + 1), c x =
        (n - (l + 1)) / (n - l) * ∑ e ∈ B, ∑ x ∈ pre e l, c x := by
      have : ∑ e ∈ B, ∑ x ∈ pre e (l + 1), c x =
          ∑ e ∈ B, c (e.symm ⟨l, hl'⟩) + ∑ e ∈ B, ∑ x ∈ pre e l, c x := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ => by rw [pre_succ e hl', sum_insert (notMem_pre e hl')]
      rw [this]
      rw [← hn] at h1
      field_simp
      linarith
    have h3 : ∑ e ∈ B, 1 * Y l e = |∑ e ∈ B, ∑ x ∈ pre e l, c x| / (n - l) := by
      have h4 : ∀ e ∈ B, ∑ x ∈ pre e l, c x = ∑ x ∈ pre e₀ l, c x := fun e he => by
        rw [pre_congr (mem_filter.1 he).2]
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h5 : ∀ e ∈ B, 1 * Y l e = |∑ x ∈ pre e₀ l, c x| / (n - l) := fun e he => by
        rw [one_mul]; simp only [hY]; rw [h4 e he]
      rw [sum_congr rfl h5, sum_const, nsmul_eq_mul]
      ring
    calc _ = |∑ e ∈ B, ∑ x ∈ pre e l, c x| / (n - l) := h3
      _ = |∑ e ∈ B, ∑ x ∈ pre e (l + 1), c x| / (n - (l + 1)) := by
          rw [h2, abs_mul, abs_of_pos (div_pos hd hd')]; field_simp
      _ ≤ (∑ e ∈ B, |∑ x ∈ pre e (l + 1), c x|) / (n - (l + 1)) :=
          div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hd.le
      _ = _ := by
          rw [sum_div]; exact sum_congr rfl fun e _ => by simp only [hY, one_mul]; push_cast; rfl
  have hYle : ∀ l ≤ i, q * n ≤ n - l := fun l hl => by
    have : (l : ℝ) ≤ i := by exact_mod_cast hl
    linarith
  have hqn0 : 0 < q * n := by positivity
  have hY0 : ∀ l ≤ i, ∀ e, 0 ≤ Y l e := fun l hl e =>
    div_nonneg (abs_nonneg _) (hqn0.le.trans (hYle l hl))
  have hD := doob (fun _ => zero_le_one) hsub hY0 (by linarith : 1 < s)
  simp only [one_mul] at hD
  have hN : (0 : ℝ) < Fintype.card (Ord α) := by
    have : Nonempty (Ord α) := ⟨Fintype.equivFin α⟩
    exact_mod_cast Fintype.card_pos
  -- compare the two maxima
  have h1 : ∀ e, runMax (fun l e => |∑ x ∈ pre e l, c x|) i e ^ s ≤ n ^ s * runMax Y i e ^ s := by
    intro e
    have hM : 0 ≤ runMax Y i e := (hY0 0 (by omega) e).trans (le_runMax Y (Nat.zero_le _) e)
    rw [← Real.mul_rpow hn0 hM]
    refine Real.rpow_le_rpow ((abs_nonneg _).trans
      (le_runMax (fun l e => |∑ x ∈ pre e l, c x|) (Nat.zero_le i) e)) (runMax_le fun l hl => ?_) hs0.le
    have h2 := le_runMax Y hl e
    have h3 : 0 < n - l := hqn0.trans_le (hYle l hl)
    simp only [hY] at h2
    rw [div_le_iff₀ h3] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) hM
  have h2 : ∀ e, Y i e ^ s ≤ (1 / (q * n)) ^ s * |∑ x ∈ pre e i, c x| ^ s := by
    intro e
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
    refine Real.rpow_le_rpow (hY0 i le_rfl e) ?_ hs0.le
    simp only [hY]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hqn0 hqn
  have h3 : (s / (s - 1)) ^ s ≤ 2 ^ s := by
    refine Real.rpow_le_rpow (div_nonneg hs0.le (by linarith)) ?_ hs0.le
    rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : ∑ e, runMax (fun l e => |∑ x ∈ pre e l, c x|) i e ^ s ≤
      (2 / q) ^ s * ∑ e : Ord α, |∑ x ∈ pre e i, c x| ^ s := by
    have hs1 : 0 ≤ ∑ e : Ord α, |∑ x ∈ pre e i, c x| ^ s :=
      sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    calc _ ≤ n ^ s * ∑ e, runMax Y i e ^ s := by
          rw [mul_sum]; exact sum_le_sum fun e _ => h1 e
      _ ≤ n ^ s * ((s / (s - 1)) ^ s * ∑ e, Y i e ^ s) :=
          mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hn0 _)
      _ ≤ n ^ s * (2 ^ s * ((1 / (q * n)) ^ s * ∑ e : Ord α, |∑ x ∈ pre e i, c x| ^ s)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h3 ?_ (sum_nonneg fun e _ =>
            Real.rpow_nonneg (hY0 i le_rfl e) _) (by positivity)) (Real.rpow_nonneg hn0 _)
          rw [mul_sum]; exact sum_le_sum fun e _ => h2 e
      _ = (n * (2 * (1 / (q * n)))) ^ s * ∑ e : Ord α, |∑ x ∈ pre e i, c x| ^ s := by
          rw [Real.mul_rpow hn0 (by positivity), Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ = _ := by congr 2; field_simp
  rw [← expect_pre hin'.le (fun X => |∑ x ∈ X, c x| ^ s), Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h4 hN.le

/-- **Lemma 17 (c).** `V = (i/|α|) ‖c‖²`, `L` bounds `|c|`. -/
theorem expect_max_prefix_rpow {c : α → ℝ} (hc : ∑ x, c x = 0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, |c x| ≤ L) {q : ℝ} (hq : 0 < q) {i : ℕ}
    (hi : (i : ℝ) ≤ (1 - q) * Fintype.card α) {s : ℝ} (hs : 2 ≤ s) :
    𝔼 e : Ord α, runMax (fun l e => |∑ x ∈ pre e l, c x|) i e ^ s ≤
      (2 / q) ^ s * (momC s * (√((i : ℝ) / Fintype.card α * ∑ x, c x ^ 2) ^ s +
        (i : ℝ) / Fintype.card α * (∑ x, c x ^ 2) * L ^ (s - 2))) := by
  refine (expect_max_prefix hc hq hi hs).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  have h1 : i ≤ (univ : Finset α).card := by
    have : (i : ℝ) ≤ Fintype.card α := by
      nlinarith [(Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α)]
    rw [card_univ]; exact_mod_cast this
  have := smean_abs_rpow h1 hc hL0 (fun x _ => hL x) hs
  rwa [card_univ] at this

/-- **Lemma 17 (c)**, in terms of `‖c‖`. -/
theorem expect_max_prefix_le_norm {c : α → ℝ} (hc : ∑ x, c x = 0) {q : ℝ} (hq : 0 < q) {i : ℕ}
    (hi : (i : ℝ) ≤ (1 - q) * Fintype.card α) {s : ℝ} (hs : 2 ≤ s) :
    𝔼 e : Ord α, runMax (fun l e => |∑ x ∈ pre e l, c x|) i e ^ s ≤
      (2 / q) ^ s * (2 * momC s * √(∑ x, c x ^ 2) ^ s) := by
  refine (expect_max_prefix hc hq hi hs).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  have h1 : i ≤ (univ : Finset α).card := by
    have : (i : ℝ) ≤ Fintype.card α := by
      nlinarith [(Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α)]
    rw [card_univ]; exact_mod_cast this
  exact smean_abs_rpow_le_norm h1 hc hs

/-- Means over the subsets of a finite set `M` and over the subsets of the type `M` agree. -/
lemma smean_subtype {β : Type*} [DecidableEq β] (M : Finset β) (k : ℕ) (f : Finset β → ℝ) :
    smean (univ : Finset {x // x ∈ M}) k (fun X => f (X.map (Function.Embedding.subtype _))) =
      smean M k f := by
  have h : (univ : Finset {x // x ∈ M}).map (Function.Embedding.subtype _) = M := by
    ext x; simp
  conv_rhs => rw [← h]
  rw [smean_eq, smean_eq, powersetCard_map, sum_map, card_map]
  rfl

end LastTools
