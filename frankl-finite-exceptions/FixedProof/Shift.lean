module

public import FixedProof.SignTail
public import FixedProof.PrescribedMean

@[expose] public section

open Finset

namespace Last.Signs

/-- The centered score shift for a fixed label in a row whose zero-rank
sample has size `k`. `included` records the status forced by the pin. -/
noncomputable def rowShift (M k : ℕ) (included : Bool) (score : ℝ) : ℝ :=
  ((if included then 1 else 0) * M - k) / ((M : ℝ) - 1) * score

theorem fixed_status_mean {α : Type*} [DecidableEq α] (I : Finset α) {x : α}
    (hx : x ∈ I) (c : α → ℝ) (centre : ∑ y ∈ I, c y = 0)
    {k : ℕ} (included : Bool) (fit : k ≤ I.card)
    (status : included = false → k < I.card) (pos : included = true → 0 < k) :
    LastTools.smean (I.erase x) (k - if included then 1 else 0)
      (fun A => ∑ y ∈ (if included then insert x A else A), c y) =
      rowShift I.card k included (c x) := by
  have erase : ((I.erase x).card : ℝ) = I.card - 1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]
    norm_num
  cases included
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, rowShift, zero_mul, zero_sub]
    rw [side_mean_without_label I hx c centre (by rw [card_erase_of_mem hx]; have := status rfl; omega),
      erase, neg_div]
  · simp only [↓reduceIte, rowShift, one_mul]
    have hk := pos rfl
    rw [side_mean_with_label I hx c centre (by rw [card_erase_of_mem hx]; omega),
      erase, Nat.cast_sub hk, Nat.cast_one]
    have hM : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
    rcases hM.eq_or_lt with h | h
    · have hk₁ : (k : ℝ) = 1 := by
        have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h₂ : (k : ℝ) ≤ I.card := by exact_mod_cast fit
        linarith
      obtain ⟨y, hy⟩ := card_eq_one.mp (by exact_mod_cast h.symm : I.card = 1)
      have xy : x = y := by simpa [hy] using hx
      have hc : c x = 0 := by simpa [hy, xy] using centre
      simp [hc]
    · field_simp
      ring

/-- A chosen hole is absent from every row. The correction to minus its
score has the exact factor `(t - 1)/(m - 1)`. -/
theorem hole_shift (r m K t : ℕ) (hm : m = t + r * K) (hM : 1 < m)
    (score : ℝ) :
    (∑ _i ∈ range r, rowShift m K false score) + score =
      ((t : ℝ) - 1) / ((m : ℝ) - 1) * score := by
  have h : (m : ℝ) = t + r * K := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast hM
  simp only [rowShift, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_sub,
    sum_const, card_range, nsmul_eq_mul]
  field_simp
  linear_combination score * h

/-- A chosen repeat appears in exactly two rows. Here its signed score is
minus its ordinary score, so the ideal shift is plus its ordinary score. -/
theorem repeat_shift (r N J t u : ℕ) (rows : Finset ℕ) (hrows : rows ⊆ range r)
    (two : rows.card = 2) (hN : 1 < N) (outside : r * J = N + t + u)
    (score : ℝ) :
    (∑ i ∈ range r, rowShift N J (decide (i ∈ rows)) score) - score =
      -((t : ℝ) + u - 1) / ((N : ℝ) - 1) * score := by
  classical
  have h : (r : ℝ) * J = N + t + u := by exact_mod_cast outside
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast hN
  have count :
      (∑ i ∈ range r, if i ∈ rows then (1 : ℝ) else 0) = 2 := by
    rw [← sum_filter]
    have sel : (range r).filter (· ∈ rows) = rows := by
      ext i; exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨hrows hi, hi⟩⟩
    rw [sel, sum_const, nsmul_eq_mul, two, mul_one]
    norm_num
  simp only [rowShift, decide_eq_true_eq, ← sum_mul, ← sum_div, sum_sub_distrib,
    ← sum_mul, count, sum_const, card_range, nsmul_eq_mul]
  field_simp
  linear_combination -score * h

end Last.Signs
