module

public import TT.Successor

@[expose] public section

/-! Six-label envelopes. Support and allowed-set definitions adapt the two-point module Five. Integer tests use the twelve six-point comparisons. -/
namespace TT.Six
open Finset Cells
def support (E : Family 6) : PointSet 6 := univ.filter fun i => {i} ∈ E
def len (E : Family 6) := (support E).card
def suffix (a : ℕ) : PointSet 6 := univ.filter fun i => 6 ≤ i.val+a

def allowed (a b c : ℕ) : Family 6 := univ.filter fun X =>
  X ⊆ suffix a ∧ ∀ i ∈ suffix b, ∀ j ∈ suffix c, (X ∪ {i} ∪ {j}).card ≤ 3

theorem final_segments : ∀ S : PointSet 6,
    (∀ i ∈ S, ∀ j : Fin 6, i < j → j ∈ S) → S = suffix S.card := by decide +kernel

theorem support_eq {E : Family 6} (hr : Right E) : support E = suffix (len E) := by
  apply final_segments
  intro i hi j hij
  have h := hr _ (mem_filter.mp hi).2 i (mem_singleton_self _) j hij (by simp [hij.ne'])
  simpa [support] using h

theorem six_tie : allowed 6 3 4 ⊆ ball (univ : PointSet 6) 1 := by decide +kernel


def cube (a : ℕ) : Family 6 := univ.filter fun X => X ⊆ suffix a
def cap (a : ℕ) : Family 6 := univ.filter fun X => (X ∪ suffix a).card ≤ 2
def top (a b : ℕ) : Family 6 := univ.filter fun X =>
  (X ∪ suffix a).card ≤ 2 ∨ ((X ∪ suffix a).card = 3 ∧ suffix b ⊆ X ∪ suffix a)

def upper (G : Family 6) := ∑ X ∈ G, 441743^X.card * 558258^(6-X.card)
def test (G : Family 6) (a : ℕ) : Prop :=
  upper G * 10000^3 ≤ a^3 * 558257^3 * grid^3
instance (G : Family 6) (a : ℕ) : Decidable (test G a) := by unfold test; infer_instance

theorem test_bound {G E : Family 6} {a : ℕ} (ht : test G a) (he : E ⊆ G) :
    normPow (e 6) (mass Q E) ≤ a/10000 := by
  have h : mass Q G ≤ (upper G:ℝ)/grid^6 := by
    rw [mass_atom,upper,Nat.cast_sum,div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro X _
    rw [← div_eq_mul_inv]
    unfold atom wt
    apply le_trans (mul_le_mul (pow_le_pow_left₀ Q_pos.le q6 X.card)
      (pow_le_pow_left₀ P_pos.le p6 (6-X.card)) (pow_nonneg P_pos.le _) (by positivity))
    rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le (card_finset_fin_le X)]
    push_cast
    exact le_rfl
  have hl : 558257/(grid:ℝ) ≤ P := le_trans (by norm_num [lo,grid]) bracket.1
  have hp := P_pos
  have hg : (0:ℝ) < grid := by norm_num [grid]
  apply upRoot (d := 3) (by decide) (div_nonneg (mass_nonneg Q_pos.le Q_lt_one.le _)
    (pow_nonneg hp.le _)) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply ((mass_mono Q_pos Q_lt_one he).trans h).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3)
    (by positivity))
  unfold test at ht
  have hh : (upper G:ℝ)*10000^3 ≤ (a:ℝ)^3*558257^3*(grid:ℝ)^3 := by exact_mod_cast ht
  field_simp
  linarith

set_option maxHeartbeats 1000000 in
theorem c0 : test (cube 0) 5583 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem c1 : test (cube 1) 6780 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem c2 : test (cube 2) 8235 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem c3 : test (cube 3) 10001 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem d5 : test (cap 1) 11560 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem j2 : test (allowed 6 2 2) 13249 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem j3 : test (allowed 3 2 4) 8862 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem k3 : test (allowed 6 2 3) 11222 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem j4 : test (allowed 6 2 4) 10351 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t00 : test (top 0 0) 16335 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t01 : test (top 0 1) 15178 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t02 : test (top 0 2) 14389 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t03 : test (top 0 3) 13960 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t11 : test (top 1 1) 15178 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t12 : test (top 1 2) 13249 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem t13 : test (top 1 3) 12028 := by decide +kernel
end TT.Six
