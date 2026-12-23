module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Cut counts of a row between two boundary letters, and signals. -/

namespace NecklaceCuts

/-- `1` if the letters differ, else `0`. -/
def df (u v : Bool) : ℕ := if u = v then 0 else 1

/-- Number of letter changes of the word `u l v`. -/
def cost : Bool → List Bool → Bool → ℕ
  | u, [], v => df u v
  | u, x :: l, v => df u x + cost x l v

theorem df_self (u : Bool) : df u u = 0 := by simp [df]
theorem df_le (u v : Bool) : df u v ≤ 1 := by cases u <;> cases v <;> decide
theorem df_ne {u v : Bool} (h : u ≠ v) : df u v = 1 := by simp [df, h]
theorem df_eq {u v : Bool} (h : df u v = 0) : u = v := by
  revert h; cases u <;> cases v <;> decide
theorem df_not (u v : Bool) : df (!u) (!v) = df u v := by cases u <;> cases v <;> decide

theorem cost_parity (u : Bool) (l : List Bool) (v : Bool) : cost u l v % 2 = df u v := by
  induction l generalizing u with
  | nil => cases u <;> cases v <;> decide
  | cons x l ih =>
    have := ih x
    rw [cost]
    revert this
    cases u <;> cases v <;> cases x <;> simp [df] <;> omega

theorem cost_ge (u : Bool) (l : List Bool) (v : Bool) : df u v ≤ cost u l v := by
  have := cost_parity u l v
  omega

theorem cost_not (u : Bool) (l : List Bool) (v : Bool) :
    cost (!u) (l.map (!·)) (!v) = cost u l v := by
  induction l generalizing u with
  | nil => exact df_not u v
  | cons x l ih => simp only [List.map_cons, cost, ih, df_not]

/-- Splitting after a bead `w`. -/
theorem cost_split (u : Bool) (l : List Bool) (w : Bool) (l' : List Bool) (v : Bool) :
    cost u (l ++ w :: l') v = cost u l w + cost w l' v := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem cost_last (u : Bool) (l : List Bool) (w : Bool) : cost u (l ++ [w]) w = cost u l w := by
  rw [cost_split]; simp [cost, df_self]

/-- Splitting after a nonempty block. -/
theorem cost_append (u : Bool) (l l' : List Bool) (h : l ≠ []) (v : Bool) :
    cost u (l ++ l') v = cost u l (l.getLast h) + cost (l.getLast h) l' v := by
  obtain ⟨l0, w, rfl⟩ : ∃ l0 w, l = l0 ++ [w] := ⟨_, _, (List.dropLast_append_getLast h).symm⟩
  rw [List.getLast_append_singleton, cost_last, List.append_assoc, List.singleton_append, cost_split]

/-- For positive half period `T`, a signal changes once in any `T` consecutive steps. -/
def Signal (T : ℤ) (s : ℤ → Bool) : Prop := ∃ τ : ℤ, ∀ t, s t = decide ((t - τ) / T % 2 = 0)

theorem Signal.anti {T : ℤ} (hT : 0 < T) {s : ℤ → Bool} (h : Signal T s) (t : ℤ) :
    s (t + T) = !s t := by
  obtain ⟨τ, h⟩ := h
  rw [h, h, show t + T - τ = (t - τ) + 1 * T by ring, Int.add_mul_ediv_right _ _ hT.ne']
  rcases Int.emod_two_eq_zero_or_one ((t - τ) / T) with h1 | h1
  · rw [show ((t - τ) / T + 1) % 2 = 1 by omega]; simp [h1]
  · rw [show ((t - τ) / T + 1) % 2 = 0 by omega]; simp [h1]

/-- Inside a window shorter than `T` a signal with equal end values is constant. -/
theorem Signal.const {T : ℤ} (hT : 0 < T) {s : ℤ → Bool} (h : Signal T s) {p q r : ℤ}
    (hpq : p ≤ q) (hqr : q ≤ r) (hr : r < p + T) (e : s p = s r) : s q = s p := by
  obtain ⟨τ, h⟩ := h
  rw [h, h] at e ⊢
  have h1 : (p - τ) / T ≤ (q - τ) / T := Int.ediv_le_ediv hT (by omega)
  have h2 : (q - τ) / T ≤ (r - τ) / T := Int.ediv_le_ediv hT (by omega)
  have h3 : (r - τ) / T ≤ (p - τ) / T + 1 := by
    rw [← Int.add_mul_ediv_right _ _ hT.ne']
    exact Int.ediv_le_ediv hT (by omega)
  have h4 := decide_eq_decide.1 e
  exact decide_eq_decide.2 (by omega)

/-- A property invariant under shifts by `T` can be moved to the half period where a given signal
is `true`. -/
theorem Signal.normal {T : ℤ} (hT : 0 < T) {s : ℤ → Bool} (h : Signal T s) :
    ∃ τ : ℤ, ∀ P : ℤ → Prop, (∀ t, P (t + T) ↔ P t) → ∀ t, P t →
      ∃ t', τ ≤ t' ∧ t' < τ + T ∧ s t' = true ∧ P t' := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun P hP t ht => ⟨τ + (t - τ) % T, ?_, ?_, ?_, ?_⟩⟩
  · have := Int.emod_nonneg (t - τ) hT.ne'; omega
  · have := Int.emod_lt_of_pos (t - τ) hT; omega
  · rw [h, add_sub_cancel_left, Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hT.ne')
      (Int.emod_lt_of_pos _ hT)]; rfl
  · have key : ∀ n : ℕ, ∀ t, P (t + n * T) ↔ P t := by
      intro n
      induction n with
      | zero => intro t; simp
      | succ n ih => intro t; rw [← ih t, ← hP (t + n * T)]; push_cast; ring_nf
    have e : t = τ + (t - τ) % T + (t - τ) / T * T := by
      have := Int.emod_add_ediv_mul (t - τ) T; omega
    rcases Int.le_total 0 ((t - τ) / T) with h0 | h0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
      rw [e, hn] at ht; exact (key n _).1 ht
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.2 h0)
      have e' : τ + (t - τ) % T = t + n * T := by rw [← hn]; linarith
      rw [e']; exact (key n _).2 ht

end NecklaceCuts
