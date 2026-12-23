module

public import YS.Pattern
public import YS.Grid
import Mathlib.Data.Nat.Find

@[expose] public section

/-! # Patterns whose supported states are completely joined by the filler

The letters are `0, …, 2 r` and the letter `t` has excess `t - r` (in units of `1 / r`). A pattern
in which letter `0` joins any two supported states gives potentials with values in `{0, …, r}`,
hence laws on the grid. -/

namespace YusterSharp

open Finset
open scoped Classical

/-- Sum of the letters. -/
def val {n : ℕ} (u : List (Fin (n + 1))) : ℕ := (u.map Fin.val).sum

lemma val_append {n : ℕ} (u v : List (Fin (n + 1))) : val (u ++ v) = val u + val v := by
  simp [val]

/-- Repeating a closed walk. -/
lemma Walk.repeat {n : ℕ} {S : Type} {R : Fin (n + 1) → S → S → Prop} {u : List (Fin (n + 1))}
    {s : S} (h : Walk R u s s) (j : ℕ) :
    ∃ v, Walk R v s s ∧ v.length = j * u.length ∧ val v = j * val u := by
  induction j with
  | zero => exact ⟨[], rfl, by simp, by simp [val]⟩
  | succ j ih =>
    obtain ⟨v, h1, h2, h3⟩ := ih
    exact ⟨v ++ u, h1.append h, by rw [List.length_append, h2]; ring, by rw [val_append, h3]; ring⟩

section
variable {r m M : ℕ} {S : Type} {R : Fin (2 * r + 1) → S → S → Prop} {p : S → ℝ}

/-- The pattern on the supported states. -/
def supp (R : Fin (2 * r + 1) → S → S → Prop) (p : S → ℝ) (t : Fin (2 * r + 1)) (s s' : S) : Prop :=
  0 < p s ∧ 0 < p s' ∧ R t s s'

lemma Walk.of_supp {u : List (Fin (2 * r + 1))} : ∀ {s s' : S}, Walk (supp R p) u s s' →
    Walk R u s s' := by
  induction u with
  | nil => exact fun h => h
  | cons t u ih => rintro s s' ⟨z, h, h'⟩; exact ⟨z, h.2.2, ih h'⟩

lemma Walk.end_pos {u : List (Fin (2 * r + 1))} : ∀ {s s' : S}, Walk (supp R p) u s s' →
    0 < p s → 0 < p s' := by
  induction u with
  | nil => intro s s' h hs; cases h; exact hs
  | cons t u ih => rintro s s' ⟨z, h, h'⟩ _; exact ih h' h.2.1

/-- Short walks have excess at most `r`. -/
lemma short (hm : r * (M + 1) ^ 2 ≤ m) (hR : NoClosed m (r * (m + 1)) R)
    (h0 : ∀ s s', 0 < p s → 0 < p s' → R 0 s s') {u : List (Fin (2 * r + 1))} {s s' : S}
    (hs : 0 < p s) (hu : Walk (supp R p) u s s') (hl : u.length ≤ M) :
    val u ≤ r * u.length + r := by
  by_contra hcon
  rw [not_le] at hcon
  have hs' := hu.end_pos hs
  have h1 : Walk (supp R p) (u ++ [0]) s s := hu.append ⟨s, ⟨hs', hs, h0 _ _ hs' hs⟩, rfl⟩
  have h2 : Walk (supp R p) [0] s s := ⟨s, ⟨hs, hs, h0 _ _ hs hs⟩, rfl⟩
  obtain ⟨v, a1, a2, a3⟩ := h1.repeat (m / (u.length + 1))
  obtain ⟨z, b1, b2, b3⟩ := h2.repeat (m % (u.length + 1))
  have h4 : val (u ++ [(0 : Fin (2 * r + 1))]) = val u := by simp [val]
  have h5 : val [(0 : Fin (2 * r + 1))] = 0 := by simp [val]
  rw [h4] at a3
  rw [h5, mul_zero] at b3
  rw [List.length_append, List.length_singleton] at a2
  rw [List.length_singleton, mul_one] at b2
  have h6 := Nat.div_add_mod m (u.length + 1)
  have h7 : m % (u.length + 1) ≤ M :=
    (Nat.lt_succ_iff.1 (Nat.mod_lt m (Nat.succ_pos u.length))).trans hl
  have h8 : r * (M + 1) ≤ m / (u.length + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    calc r * (M + 1) * (u.length + 1) ≤ r * (M + 1) * (M + 1) := by gcongr
      _ = r * (M + 1) ^ 2 := by ring
      _ ≤ m := hm
  refine hR (v ++ z) s s ⟨?_, ?_⟩ (a1.append b1).of_supp
  · rw [List.length_append, a2, b2, mul_comm]; exact h6
  · change r * (m + 1) ≤ val (v ++ z)
    rw [val_append, a3, b3, add_zero]
    set j := m / (u.length + 1)
    set q := m % (u.length + 1)
    have h9 : j * (r * u.length + r + 1) ≤ j * val u := Nat.mul_le_mul_left _ hcon
    have h10 : r * m = r * ((u.length + 1) * j) + r * q := by rw [← mul_add, h6]
    have h11 : r * q ≤ r * M := Nat.mul_le_mul_left _ h7
    nlinarith

/-- Some supported walk with at most `j` arcs ends in `s` and has excess at least `N`. -/
def Reach (R : Fin (2 * r + 1) → S → S → Prop) (p : S → ℝ) (j : ℕ) (s : S) (N : ℕ) : Prop :=
  ∃ u s₀, 0 < p s₀ ∧ u.length ≤ j ∧ Walk (supp R p) u s₀ s ∧ r * u.length + N ≤ val u

/-- The potential after `j` steps. -/
noncomputable def pot (R : Fin (2 * r + 1) → S → S → Prop) (p : S → ℝ) (j : ℕ) (s : S) : ℕ :=
  Nat.findGreatest (Reach R p j s) r

lemma pot_le (j : ℕ) (s : S) : pot R p j s ≤ r := Nat.findGreatest_le r

lemma pot_mono (s : S) : Monotone fun j => pot R p j s := fun _ _ h =>
  Nat.findGreatest_mono_left (fun _ ⟨u, s₀, h0, h1, h2, h3⟩ => ⟨u, s₀, h0, h1.trans h, h2, h3⟩) r

lemma reach_pot (j : ℕ) {s : S} (hs : 0 < p s) : Reach R p j s (pot R p j s) :=
  Nat.findGreatest_spec (P := Reach R p j s) (Nat.zero_le r)
    ⟨[], s, hs, by simp, rfl, by simp [val]⟩

lemma pot_step (hm : r * (M + 1) ^ 2 ≤ m) (hR : NoClosed m (r * (m + 1)) R)
    (h0 : ∀ s s', 0 < p s → 0 < p s' → R 0 s s') {j : ℕ} (hj : j < M) {t : Fin (2 * r + 1)}
    {s s' : S} (hs : 0 < p s) (hs' : 0 < p s') (h : R t s s') :
    pot R p j s + t.val ≤ pot R p (j + 1) s' + r := by
  rcases le_total (pot R p j s + t.val) r with h1 | h1
  · omega
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨u, s₀, a0, a1, a2, a3⟩ := reach_pot (R := R) j hs
  have hw : Walk (supp R p) (u ++ [t]) s₀ s' := a2.append ⟨s', ⟨hs, hs', h⟩, rfl⟩
  have hv : val (u ++ [t]) = val u + t.val := by simp [val]
  have hl : (u ++ [t]).length = u.length + 1 := by simp
  have h2 : Reach R p (j + 1) s' N :=
    ⟨u ++ [t], s₀, a0, by omega, hw, by rw [hv, hl, mul_add]; omega⟩
  have h3 := short hm hR h0 a0 hw (by omega)
  rw [hv, hl, mul_add] at h3
  have h4 : N ≤ pot R p (j + 1) s' := Nat.le_findGreatest (by omega) h2
  omega

variable [Fintype S]

/-- The law of the potential. -/
noncomputable def potLaw (R : Fin (2 * r + 1) → S → S → Prop) (p : S → ℝ) (j : ℕ)
    (a : Fin (r + 1)) : ℝ := ∑ s, p s * ind (pot R p j s = a.1)

lemma sum_pot (j : ℕ) (g : ℕ → ℝ) : ∑ a, potLaw R p j a * g a.1 = ∑ s, p s * g (pot R p j s) := by
  simp only [potLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (⟨pot R p j s, Nat.lt_succ_iff.2 (pot_le j s)⟩ : Fin (r + 1))]
  · rw [ind_of rfl, mul_one]
  · intro b _ hb
    rw [ind_not fun h => hb (Fin.ext h.symm), mul_zero, zero_mul]
  · simp

lemma up_potLaw (j t : ℕ) : up r (potLaw R p j) t =
    ∑ s, ∑ s', ind (pot R p j s + t ≤ pot R p j s' + r) * (p s * p s') := by
  have h1 : up r (potLaw R p j) t = ∑ a, potLaw R p j a * ∑ s', p s' *
      ind (a.1 + t ≤ pot R p j s' + r) := by
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_pot j fun b => ind (a.1 + t ≤ b + r), mul_sum]
    exact sum_congr rfl fun b _ => by simp only [ind, mul_assoc]; congr
  rw [h1, sum_pot j fun a => ∑ s', p s' * ind (a + t ≤ pot R p j s' + r)]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s' _ => by ring

/-- Mass of the states whose potential changes in step `j`. -/
noncomputable def change (R : Fin (2 * r + 1) → S → S → Prop) (p : S → ℝ) (j : ℕ) : ℝ :=
  ∑ s, p s * ind (pot R p (j + 1) s ≠ pot R p j s)

lemma exists_change_le (hM : 0 < M) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) :
    ∃ j < M, M * change R p j ≤ r := by
  have h1 : ∀ s, ∑ j ∈ range M, ind (pot R p (j + 1) s ≠ pot R p j s) ≤ r := by
    intro s
    have h2 : ∀ j ∈ range M, ind (pot R p (j + 1) s ≠ pot R p j s) ≤
        (pot R p (j + 1) s : ℝ) - pot R p j s := by
      intro j _
      have h3 : pot R p j s ≤ pot R p (j + 1) s := pot_mono s (Nat.le_succ j)
      by_cases h : pot R p (j + 1) s = pot R p j s
      · rw [ind_not (not_not.2 h), h, sub_self]
      · rw [ind_of h, le_sub_iff_add_le]
        exact_mod_cast (show 1 + pot R p j s ≤ pot R p (j + 1) s by omega)
    refine (sum_le_sum h2).trans ?_
    rw [sum_range_sub fun j => (pot R p j s : ℝ)]
    have h4 : (pot R p M s : ℝ) ≤ r := by exact_mod_cast pot_le M s
    have h5 : (0 : ℝ) ≤ pot R p 0 s := Nat.cast_nonneg _
    linarith
  have h2 : ∑ j ∈ range M, change R p j ≤ r := by
    simp only [change]
    rw [sum_comm]
    calc _ = ∑ s, p s * ∑ j ∈ range M, ind (pot R p (j + 1) s ≠ pot R p j s) :=
          sum_congr rfl fun s _ => (mul_sum _ _ _).symm
      _ ≤ ∑ s, p s * r := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (hp0 s)
      _ = r := by rw [← sum_mul, hp1, one_mul]
  by_contra hcon
  push Not at hcon
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : ∑ j ∈ range M, (r : ℝ) < ∑ j ∈ range M, M * change R p j :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hM⟩ fun j hj => hcon j (mem_range.1 hj)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h3
  linarith [mul_le_mul_of_nonneg_left h2 hM0.le]

/-- **The potential argument.** -/
theorem pattern_le (hm : r * (M + 1) ^ 2 ≤ m) (hR : NoClosed m (r * (m + 1)) R)
    (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (h0 : ∀ s s', 0 < p s → 0 < p s' → R 0 s s')
    {w : Fin (2 * r) → ℝ} (hw : ∀ t, 0 ≤ w t) {γ B : ℝ} (hM : 0 < M) (hMγ : r * ∑ t, w t ≤ M * γ)
    (hsep : ∀ q : Fin (r + 1) → ℝ, (∀ s, 0 ≤ q s) → ∑ s, q s = 1 →
      ∑ t, w t * up r q (t.1 + 1) ≤ B) :
    ∑ t, w t * dens (R t.succ) p ≤ B + γ := by
  obtain ⟨j, hj, hch⟩ := exists_change_le (R := R) hM hp0 hp1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 ≤ change R p j := sum_nonneg fun s _ => mul_nonneg (hp0 s) (ind_nonneg _)
  have h1 : ∀ t : Fin (2 * r), dens (R t.succ) p ≤ up r (potLaw R p j) (t.1 + 1) + change R p j := by
    intro t
    have h2 : change R p j = ∑ s, ∑ s', ind (pot R p (j + 1) s' ≠ pot R p j s') * (p s * p s') := by
      rw [change, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum, ← sum_mul, hp1, one_mul, mul_comm]
    rw [up_potLaw, h2, dens, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun s' _ => ?_
    rcases (hp0 s).eq_or_lt with hs | hs
    · simp [← hs]
    rcases (hp0 s').eq_or_lt with hs' | hs'
    · simp [← hs']
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hs hs').le
    by_cases h : R t.succ s s'
    · have h3 := pot_step hm hR h0 hj hs hs' h
      rw [Fin.val_succ] at h3
      by_cases h4 : pot R p (j + 1) s' = pot R p j s'
      · rw [ind_of h, ind_of (show pot R p j s + (t.1 + 1) ≤ pot R p j s' + r by omega)]
        linarith [ind_nonneg (pot R p (j + 1) s' ≠ pot R p j s')]
      · rw [ind_of h, ind_of h4]
        linarith [ind_nonneg (pot R p j s + (t.1 + 1) ≤ pot R p j s' + r)]
    · rw [ind_not h]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  have h2 := hsep (potLaw R p j) (fun a => sum_nonneg fun s _ => mul_nonneg (hp0 s) (ind_nonneg _))
    (by have := sum_pot (R := R) (p := p) j fun _ => 1
        simpa [hp1] using this)
  have h3 : (∑ t, w t) * change R p j ≤ γ := by
    refine le_of_mul_le_mul_left ?_ hM0
    calc M * ((∑ t, w t) * change R p j) = (∑ t, w t) * (M * change R p j) := by ring
      _ ≤ (∑ t, w t) * r := mul_le_mul_of_nonneg_left hch (sum_nonneg fun t _ => hw t)
      _ ≤ _ := by linarith
  calc _ ≤ ∑ t, w t * (up r (potLaw R p j) (t.1 + 1) + change R p j) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (hw t)
    _ = ∑ t, w t * up r (potLaw R p j) (t.1 + 1) + (∑ t, w t) * change R p j := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
    _ ≤ _ := add_le_add h2 h3

end

end YusterSharp
