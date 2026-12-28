module

public import Joined.FiniteHistoryAverage
public import Joined.HiddenFieldCoordinates
public import Joined.HiddenPartTower
public import Joined.Long.TrialRounding
public import Joined.OrderPrefixTransitions
public import Joined.Window.ScoreMoment

@[expose] public section

/-! The first stop of §33.5: the next label of the chain is uniform among all unused labels,
and in a trial it belongs to the other row. The two averages are compared for every
observed row separately, with an error `1/s` for another row with `s` labels inside. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem sample_card {α : Type*} [DecidableEq α] {M : Finset α} {s : ℕ} (hs : 1 ≤ s)
    (hM : s ≤ M.card) {a : α} (ha : a ∈ M) :
    (M.card : ℝ) * ((M.powersetCard s).filter (a ∈ ·)).card = s * (M.powersetCard s).card := by
  have h1 := card_filter_powersetCard_subset {a} M s (singleton_subset_iff.mpr ha)
    (by simpa using hs)
  simp only [singleton_subset_iff, card_singleton] at h1
  rw [h1, card_powersetCard]
  have h2 := Nat.choose_mul (n := M.card) (show 1 ≤ s by omega)
  simp only [Nat.choose_one_right] at h2
  have h3 : (M.card.choose s : ℝ) * s = M.card * ((M.card - 1).choose (s - 1) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Double counting of a label and a set that contains it. -/
theorem sample_marked {α : Type*} [DecidableEq α] {M : Finset α} {s : ℕ} (hs : 1 ≤ s)
    (hM : s ≤ M.card) (q : α → ℝ) (ψ : Finset α → ℝ) :
    𝔼 a ∈ M, q a * 𝔼 Y ∈ (M.powersetCard s).filter (a ∈ ·), ψ Y =
      𝔼 Y ∈ M.powersetCard s, (∑ a ∈ Y, q a) / s * ψ Y := by
  have hM0 : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hS0 : (0:ℝ) < (M.powersetCard s).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr hM)
  simp only [expect_eq_sum_div_card]
  have h1 (a) (ha : a ∈ M) : q a * ((∑ Y ∈ (M.powersetCard s).filter (a ∈ ·), ψ Y) /
      ((M.powersetCard s).filter (a ∈ ·)).card) =
      M.card / (s * (M.powersetCard s).card) *
        ∑ Y ∈ M.powersetCard s, if a ∈ Y then q a * ψ Y else 0 := by
    have hc := sample_card hs hM ha
    have h0 : (0:ℝ) < ((M.powersetCard s).filter (a ∈ ·)).card := by
      by_contra h
      have : ((M.powersetCard s).filter (a ∈ ·)).card = (0:ℝ) :=
        le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
      rw [this, mul_zero] at hc
      exact absurd hc (mul_pos hs0 hS0).ne
    rw [← hc, ← sum_filter, ← mul_sum]
    field_simp
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  have h2 (Y) (hY : Y ∈ M.powersetCard s) : ∑ a ∈ M, (if a ∈ Y then q a * ψ Y else 0) =
      (∑ a ∈ Y, q a) * ψ Y := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hY).1, sum_mul]
  rw [sum_congr rfl h2]
  simp only [div_mul_eq_mul_div, ← sum_div]
  field_simp

/-- `𝖠` against `𝖠′`: a uniform unused label against a label of the other row. -/
theorem stop_sample_le {α : Type*} [DecidableEq α] {M : Finset α} {s : ℕ} (hs : 2 ≤ s)
    (hM : s ≤ M.card) (q : α → ℝ) (ψ : Finset α → ℝ) (hq : ∀ a ∈ M, q a ∈ Set.Icc (0:ℝ) 1)
    (hψ : ∀ Y ∈ M.powersetCard s, ψ Y ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 a ∈ M, q a) * 𝔼 Y ∈ M.powersetCard s, ψ Y ≤
      2 * 𝔼 a ∈ M, q a * 𝔼 Y ∈ (M.powersetCard s).filter (a ∈ ·), ψ Y + 1 / s := by
  rw [sample_marked (by omega) hM]
  have hM0 : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hS : (M.powersetCard s).Nonempty := powersetCard_nonempty.mpr hM
  have hMne : M.Nonempty := card_pos.mp (by omega)
  set S := M.powersetCard s with hSdef
  set A := 𝔼 a ∈ M, q a with hA
  set E := 𝔼 Y ∈ S, ψ Y with hE
  have hA0 : 0 ≤ A := expect_nonneg fun a ha => (hq a ha).1
  have hE0 : 0 ≤ E := expect_nonneg fun Y hY => (hψ Y hY).1
  let B (Y : Finset α) := (∑ a ∈ Y, q a) / s
  have hAsum : ∑ a ∈ M, q a = M.card * A := by
    rw [hA, expect_eq_sum_div_card]; field_simp
  have hvar : 𝔼 Y ∈ S, (B Y - A)^2 ≤ A / s := by
    have h1 := centered_slice_second_moment M (fun a => q a - A) hs hM (by
      rw [sum_sub_distrib, hAsum, sum_const, nsmul_eq_mul, sub_self])
    have h2 (Y) (hY : Y ∈ S) : (B Y - A)^2 = (∑ a ∈ Y, (q a - A))^2 / s^2 := by
      rw [sum_sub_distrib, sum_const, (mem_powersetCard.mp hY).2, nsmul_eq_mul]
      change ((∑ a ∈ Y, q a) / s - A)^2 = _
      rw [← div_pow, sub_div, mul_div_cancel_left₀ A hs0.ne']
    have h3 : ∑ a ∈ M, (q a - A)^2 ≤ M.card * A := by
      have : ∑ a ∈ M, (q a - A)^2 ≤ ∑ a ∈ M, (q a - 2 * A * q a + A^2) :=
        sum_le_sum fun a ha => by nlinarith only [(hq a ha).1, (hq a ha).2]
      refine this.trans ?_
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hAsum, sum_const, nsmul_eq_mul]
      nlinarith only [mul_nonneg hM0.le (sq_nonneg A)]
    have hS0 : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    rw [expect_eq_sum_div_card, sum_congr rfl h2, ← sum_div, div_div, div_le_iff₀ (by positivity)]
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    field_simp
    exact mul_comm _ _
  have hcs : (𝔼 Y ∈ S, (B Y - A) * ψ Y)^2 ≤ A / s * E := by
    have h1 := expect_mul_sq_le_sq_mul_sq S (fun Y => B Y - A) ψ
    refine h1.trans (mul_le_mul hvar (expect_le_expect fun Y hY => ?_)
      (expect_nonneg fun _ _ => sq_nonneg _) (by positivity))
    nlinarith only [(hψ Y hY).1, (hψ Y hY).2]
  have hsplit : 𝔼 Y ∈ S, B Y * ψ Y = 𝔼 Y ∈ S, (B Y - A) * ψ Y + A * E := by
    rw [hE, mul_expect, ← expect_add_distrib]; exact expect_congr rfl fun _ _ => by ring
  change A * E ≤ 2 * 𝔼 Y ∈ S, B Y * ψ Y + 1 / s
  rw [hsplit]
  set D := 𝔼 Y ∈ S, (B Y - A) * ψ Y
  have hx : 0 ≤ A * E := mul_nonneg hA0 hE0
  have h4 : D^2 ≤ ((A * E + 1 / s) / 2)^2 := by
    refine hcs.trans ?_
    have h5 := sq_nonneg (A * E - 1 / s)
    have h6 : A / s * E = A * E * (1 / s) := by ring
    rw [h6]; nlinarith only [h5]
  have h7 := (abs_le_of_sq_le_sq' h4 (by positivity)).1
  linarith

open Classical in
/-- Averaging first over the orders with the same history. -/
theorem expect_history {Ω H : Type*} [Fintype Ω] [Fintype H] (h : Ω → H) (f : Ω → ℝ) :
    𝔼 p : Ω, f p = 𝔼 p : Ω, 𝔼 p' ∈ univ.filter (fun p' => h p' = h p), f p' := by
  have h1 := finite_history_average_integral (fun _ : Ω => (1:ℝ)) f h (fun _ => zero_le_one)
  simp only [one_mul, finite_history_unweighted_expect] at h1
  have h2 := h1 (fun _ => True)
  simp only [ite_true] at h2
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← h2]

open Classical in
/-- Orders with the same first `k` labels in the same positions. -/
noncomputable def orderFiber {n : ℕ} (k : ℕ) (p : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun p' => finiteOrderHistory k p' = finiteOrderHistory k p

theorem expect_order_fiber {n : ℕ} (k : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    𝔼 p, f p = 𝔼 p, 𝔼 p' ∈ orderFiber k p, f p' := by
  classical
  refine (expect_history (finiteOrderHistory k) f).trans (expect_congr rfl fun p _ => ?_)
  exact expect_congr (by ext p'; simp only [orderFiber, mem_filter]) fun _ _ => rfl

theorem order_fiber_prefix {n j k : ℕ} (hjk : j ≤ k) {p p' : Equiv.Perm (Fin n)}
    (hp : p' ∈ orderFiber k p) : orderedPrefix p' j = orderedPrefix p j := by
  classical
  exact prefix_eq_of_history_eq (finite_order_history_nested hjk (mem_filter.mp hp).2)

theorem order_fiber_terminal {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) (p : Equiv.Perm (Fin n))
    (F : Row n → ℝ) : 𝔼 p' ∈ orderFiber k p, F (orderedPrefix p' l) =
      𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix p k), F A := by
  classical
  have h := order_history_terminal_uniform hkl hl p F
  refine Eq.trans (expect_congr ?_ fun _ _ => rfl)
    (h.trans (expect_congr ?_ fun _ _ => rfl))
  · ext p'; simp only [orderFiber, mem_filter]
  · ext Y; simp only [hiddenPartRows, mem_filter]

theorem order_fiber_next {n k : ℕ} (hk : k < n) (p : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    𝔼 p' ∈ orderFiber k p, F (orderedPrefix p' (k+1)) =
      𝔼 a ∈ (orderedPrefix p k)ᶜ, F (insert a (orderedPrefix p k)) := by
  classical
  refine Eq.trans (expect_congr ?_ fun _ _ => rfl) (ordered_prefix_history_addition_law hk p F)
  ext p'; simp only [orderFiber, mem_filter]

/-- The same for a uniform order of `Fin n`. The stop at position `k` depends on the prefix
and on the next label. On the left the other row is independent of the next label. On the
right it consists of the next `l - k` labels of the order. -/
theorem stop_prefix_le {n k l : ℕ} (hkl : k + 2 ≤ l) (hl : l ≤ n) (q : Row n → Row n → ℝ)
    (ψ : Row n → Row n → ℝ) (hq : ∀ X Y, q X Y ∈ Set.Icc (0:ℝ) 1)
    (hψ : ∀ X Y, ψ X Y ∈ Set.Icc (0:ℝ) 1) :
    𝔼 p : Equiv.Perm (Fin n), q (orderedPrefix p k) (orderedPrefix p (k+1)) *
        𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix p k), ψ (orderedPrefix p k) A ≤
      2 * (𝔼 p : Equiv.Perm (Fin n), q (orderedPrefix p k) (orderedPrefix p (k+1)) *
        ψ (orderedPrefix p k) (orderedPrefix p l)) + 1 / ((l - k : ℕ) : ℝ) := by
  classical
  let V (X Y : Row n) := 𝔼 A ∈ hiddenPartRows .contains l Y, ψ X A
  -- average first over the labels after the next one
  have hR : 𝔼 p : Equiv.Perm (Fin n), q (orderedPrefix p k) (orderedPrefix p (k+1)) *
        ψ (orderedPrefix p k) (orderedPrefix p l) =
      𝔼 p : Equiv.Perm (Fin n), q (orderedPrefix p k) (orderedPrefix p (k+1)) *
        V (orderedPrefix p k) (orderedPrefix p (k+1)) := by
    rw [expect_order_fiber (k+1)]
    refine expect_congr rfl fun p _ => ?_
    unfold V
    rw [← order_fiber_terminal (show k+1 ≤ l by omega) hl p, mul_expect]
    refine expect_congr rfl fun p' hp' => ?_
    rw [order_fiber_prefix (Nat.le_succ k) hp', order_fiber_prefix le_rfl hp']
  have hfix (F : Row n → Row n → ℝ) :
      𝔼 p : Equiv.Perm (Fin n), F (orderedPrefix p k) (orderedPrefix p (k+1)) =
      𝔼 p : Equiv.Perm (Fin n), 𝔼 a ∈ (orderedPrefix p k)ᶜ,
        F (orderedPrefix p k) (insert a (orderedPrefix p k)) := by
    rw [expect_order_fiber k]
    refine expect_congr rfl fun p _ => ?_
    rw [← order_fiber_next (show k < n by omega) p (F (orderedPrefix p k))]
    refine expect_congr rfl fun p' hp' => ?_
    rw [order_fiber_prefix le_rfl hp']
  rw [hR]
  refine (hfix fun X Y => q X Y * V X X).trans_le ?_
  rw [hfix fun X Y => q X Y * V X Y, mul_expect]
  have hconst : (1 / ((l - k : ℕ) : ℝ)) = 𝔼 _p : Equiv.Perm (Fin n), 1 / ((l - k : ℕ) : ℝ) :=
    (expect_const univ_nonempty _).symm
  rw [hconst, ← expect_add_distrib]
  refine expect_le_expect fun p _ => ?_
  set X := orderedPrefix p k with hX
  have hcard : X.card = k := prefix_permutation_card p (by omega)
  have hM : l - k ≤ (Xᶜ).card := by rw [card_compl, Fintype.card_fin, hcard]; omega
  have e1 : V X X = 𝔼 Y ∈ Xᶜ.powersetCard (l - k), ψ X (X ∪ Y) := by
    rw [← expect_supersets_by_extensions X hcard (by omega) (ψ X)]
    exact expect_congr (by ext Y; simp only [hiddenPartRows, mem_filter]) fun _ _ => rfl
  have e2 (a : Fin n) (ha : a ∈ Xᶜ) : V X (insert a X) =
      𝔼 Y ∈ (Xᶜ.powersetCard (l - k)).filter (a ∈ ·), ψ X (X ∪ Y) := by
    have h1 := expect_containing_extensions_with_test X {a}
      (disjoint_singleton_right.mpr (mem_compl.mp ha)) hcard (show k ≤ l by omega) (ψ X)
    simp only [singleton_subset_iff, union_singleton] at h1
    exact h1
  rw [← expect_mul, e1]
  refine (stop_sample_le (show 2 ≤ l - k by omega) hM (fun a => q X (insert a X))
    (fun Y => ψ X (X ∪ Y)) (fun _ _ => hq _ _) (fun _ _ => hψ _ _)).trans_eq ?_
  congr 2
  exact expect_congr rfl fun a ha => by rw [e2 a ha]

end WindowLong
