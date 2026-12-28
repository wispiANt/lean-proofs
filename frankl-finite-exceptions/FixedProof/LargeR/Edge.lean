module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The inequality behind Lemma 1: `C(r K + (r-1) e, K) < C(r K + e, K + e)` for `K, e ≥ 1`, `r ≥ 3`. Induction on `e`.
The quotient on the left grows by at most `(N + 1) / (N + 1 - q K)`, `N = r K + q e`, `q = r - 1` (`raise`). -/
namespace LargeR

theorem raise {N K A : ℕ} (hK : 1 ≤ K) : ∀ q : ℕ, A + q * K = N + 1 → 1 ≤ A →
    (N + q).choose K * A ≤ N.choose K * (N + 1) ∧ (2 ≤ q → (N + q).choose K * A < N.choose K * (N + 1)) := by
  intro q
  induction q generalizing A with
  | zero => intro h _; exact ⟨by rw [show A = N + 1 by omega]; rfl, fun h => by omega⟩
  | succ q ih =>
    intro h hA
    have h' : A + K + q * K = N + 1 := by rw [← h]; ring
    have h1 := (ih h' (by omega)).1
    obtain ⟨B, hB⟩ : ∃ B, N + q + 1 = B + K := ⟨N + q + 1 - K, by omega⟩
    have h2 : (N + q).choose K * (B + K) = (N + (q + 1)).choose K * B := by
      have := Nat.choose_mul_succ_eq (N + q) K
      rw [show N + q + 1 - K = B by omega, hB] at this
      rw [this, show N + (q + 1) = B + K by omega]
    have hq : A + K + q * K = N + 1 := h'
    have hAB : A ≤ B := by omega
    have hB0 : 0 < B := by omega
    have hc : 0 < (N + q).choose K := Nat.choose_pos (by
      have : q * K + K ≤ N := by omega
      omega)
    -- `(B + K) A ≤ (A + K) B`
    have key : (B + K) * A + K * (B - A) = (A + K) * B := by
      obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le hAB
      rw [Nat.add_sub_cancel_left]; ring
    have e1 : (N + (q + 1)).choose K * A * B = (N + q).choose K * ((B + K) * A) := by
      calc _ = (N + (q + 1)).choose K * B * A := by ring
        _ = _ := by rw [← h2]; ring
    have e2 : (N + q).choose K * ((A + K) * B) ≤ N.choose K * (N + 1) * B := by
      calc _ = (N + q).choose K * (A + K) * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    refine ⟨Nat.le_of_mul_le_mul_right (c := B) ?_ hB0, fun hq2 => Nat.lt_of_mul_lt_mul_right (a := B) ?_⟩
    · rw [e1]; exact (Nat.mul_le_mul_left _ (by omega)).trans e2
    · rw [e1]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ hc) e2
      have : 0 < K * (B - A) := Nat.mul_pos hK (by omega)
      omega

theorem edge_choose {q K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) : ∀ e : ℕ,
    ((q + 1) * K + q * (e + 1)).choose K < ((q + 1) * K + (e + 1)).choose (K + (e + 1)) := by
  -- one step, from `≤` to `<`
  have step : ∀ e, ((q + 1) * K + q * e).choose K ≤ ((q + 1) * K + e).choose (K + e) →
      ((q + 1) * K + q * (e + 1)).choose K < ((q + 1) * K + (e + 1)).choose (K + (e + 1)) := by
    intro e h
    have h1 := (raise (N := (q + 1) * K + q * e) (A := K + q * e + 1) hK q (by ring) (by omega)).2 hq
    have h2 : ((q + 1) * K + e + 1) * ((q + 1) * K + e).choose (K + e) =
        ((q + 1) * K + (e + 1)).choose (K + (e + 1)) * (K + e + 1) := Nat.add_one_mul_choose_eq _ _
    have hqe : e ≤ q * e := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (q + 1) * K + q * e + q = (q + 1) * K + q * (e + 1) by ring] at h1
    refine Nat.lt_of_mul_lt_mul_right (a := (K + q * e + 1) * (K + e + 1)) ?_
    have key : ((q + 1) * K + q * e + 1) * (K + e + 1) ≤ ((q + 1) * K + e + 1) * (K + q * e + 1) := by
      obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hqe
      rw [hf]; nlinarith [Nat.zero_le (q * K * f)]
    calc _ = ((q + 1) * K + q * (e + 1)).choose K * (K + q * e + 1) * (K + e + 1) := by ring
      _ < ((q + 1) * K + q * e).choose K * ((q + 1) * K + q * e + 1) * (K + e + 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ ≤ ((q + 1) * K + e).choose (K + e) * (((q + 1) * K + q * e + 1) * (K + e + 1)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ h
      _ ≤ ((q + 1) * K + e).choose (K + e) * (((q + 1) * K + e + 1) * (K + q * e + 1)) := Nat.mul_le_mul_left _ key
      _ = (((q + 1) * K + e + 1) * ((q + 1) * K + e).choose (K + e)) * (K + q * e + 1) := by ring
      _ = _ := by rw [h2]; ring
  intro e
  induction e with
  | zero => exact step 0 (by simp)
  | succ e ih => exact step (e + 1) ih.le

end LargeR
