module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.SuccPred
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Cutoffs and their composition, for one outcome

Everything here is deterministic. `cnt B L ψ` is the largest `u ∈ (-B, L]` with `ψ u`, or `-B`, for a condition `ψ` that is
preserved when `u` decreases. The positions `pos φ c k` start at `0` and apply the cutoffs of the rows `c, c + 1, …`.
-/

open Finset

namespace Packets

/-- the indicator of a proposition -/
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]
lemma ind_true {p : Prop} [Decidable p] (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_false {p : Prop} [Decidable p] (h : ¬p) : ind p = 0 := by simp [ind, h]

lemma tel0 (g : ℤ → ℝ) {A t : ℤ} (h : A ≤ t) : ∑ u ∈ Ioc A t, (g u - g (u - 1)) = g t - g A := by
  induction t, h using Int.leInduction with
  | base => simp
  | succ t ht ih =>
    have : Ioc A (t + 1) = insert (t + 1) (Ioc A t) := by ext u; simp only [mem_Ioc, mem_insert]; omega
    rw [this, sum_insert (by simp), ih, add_sub_cancel_right]; ring

/-- Abel summation from a start `t` -/
lemma tel (g : ℤ → ℝ) {A B t : ℤ} (h1 : A ≤ t) (h2 : t ≤ B) (hA : A ≤ 0) (hB : 0 ≤ B) :
    ∑ u ∈ Ioc A B, (ind (u ≤ t) - ind (u ≤ 0)) * (g u - g (u - 1)) = g t - g 0 := by
  have key : ∀ t, A ≤ t → t ≤ B → ∑ u ∈ Ioc A B, ind (u ≤ t) * (g u - g (u - 1)) = g t - g A := by
    intro t h1 h2
    rw [← tel0 g h1]
    have : Ioc A t = (Ioc A B).filter (· ≤ t) := by ext u; simp only [mem_Ioc, mem_filter]; omega
    rw [this, sum_filter]
    exact sum_congr rfl fun u _ => by unfold ind; split_ifs <;> simp
  simp only [sub_mul, sum_sub_distrib]
  rw [key t h1 h2, key 0 hA hB]; ring

section cnt
variable (B L : ℕ) (ψ : ℤ → Prop) [DecidablePred ψ]

/-- the cutoff of a decreasing condition -/
def cnt : ℤ := -B + #{u ∈ Ioc (-(B : ℤ)) L | ψ u}

variable {B L ψ}

lemma cnt_ge : -(B : ℤ) ≤ cnt B L ψ := by unfold cnt; linarith [Int.natCast_nonneg #{u ∈ Ioc (-(B : ℤ)) L | ψ u}]

lemma cnt_le : cnt B L ψ ≤ L := by
  have h : #{u ∈ Ioc (-(B : ℤ)) L | ψ u} ≤ B + L := by
    refine (card_filter_le _ _).trans ?_
    rw [Int.card_Ioc]; omega
  have h' : ((#{u ∈ Ioc (-(B : ℤ)) L | ψ u} : ℕ) : ℤ) ≤ B + L := by exact_mod_cast h
  unfold cnt; linarith

lemma cnt_iff (hψ : ∀ u u', u ≤ u' → ψ u' → ψ u) {u : ℤ} (h1 : -(B : ℤ) < u) (h2 : u ≤ L) : ψ u ↔ u ≤ cnt B L ψ := by
  constructor
  · intro h
    have : Ioc (-(B : ℤ)) u ⊆ {u ∈ Ioc (-(B : ℤ)) L | ψ u} := by
      intro w hw; rw [mem_Ioc] at hw
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hw.1, hw.2.trans h2⟩, hψ _ _ hw.2 h⟩
    have := card_le_card this
    rw [Int.card_Ioc] at this
    unfold cnt; omega
  · intro h; by_contra hc
    have : {u ∈ Ioc (-(B : ℤ)) L | ψ u} ⊆ Ioc (-(B : ℤ)) (u - 1) := by
      intro w hw; rw [mem_filter, mem_Ioc] at hw
      refine mem_Ioc.2 ⟨hw.1.1, ?_⟩
      by_contra h3
      exact hc (hψ _ _ (by omega) hw.2)
    have := card_le_card this
    rw [Int.card_Ioc] at this
    unfold cnt at h; omega

lemma cnt_eq_sum : (cnt B L ψ : ℝ) = ∑ u ∈ Ioc (-(B : ℤ)) L, (ind (ψ u) - ind (u ≤ 0)) := by
  have h : ∑ u ∈ Ioc (-(B : ℤ)) L, ind (u ≤ 0) = B := by
    simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Ioc (-(B : ℤ)) L).filter (· ≤ 0) = Ioc (-(B : ℤ)) 0 := by ext u; simp only [mem_Ioc, mem_filter]; omega
    rw [this, Int.card_Ioc]; simp
  rw [sum_sub_distrib, h]
  simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold cnt; push_cast; ring

lemma cnt_sq (hψ : ∀ u u', u ≤ u' → ψ u' → ψ u) :
    (cnt B L ψ : ℝ) ^ 2 = ∑ u ∈ Ioc (-(B : ℤ)) L, (2 * u - 1) * (ind (ψ u) - ind (u ≤ 0)) := by
  have := tel (fun u => (u : ℝ) ^ 2) (cnt_ge (B := B) (L := L) (ψ := ψ)) cnt_le (by omega) (by omega)
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
  rw [← this]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_Ioc] at hu
  rw [ind_congr (cnt_iff hψ hu.1 hu.2)]; push_cast; ring

end cnt

section flow
open scoped Fin.NatCast Fin.CommRing
variable {r : ℕ} [NeZero r] (B L : ℕ) (φ : Fin r → ℤ → ℤ → Prop) [∀ j x y, Decidable (φ j x y)]

/-- the cutoff of row `j` with the start `x` -/
def cut (j : Fin r) (x : ℤ) : ℤ := cnt B L fun u => φ j x (x + u)

/-- positions after `k` steps from the row `c` -/
def pos (c : Fin r) : ℕ → ℤ
  | 0 => 0
  | k + 1 => pos c k + cut B L φ (c + (k : Fin r)) (pos c k)

/-- the position of the last row that is read backwards from time `0` -/
def back (j : Fin r) : ℤ := -cnt B L fun u => φ j (-u) 0

/-- acceptance increases with the left time and decreases with the right time -/
structure Mono : Prop where
  left : ∀ j x x' y, x ≤ x' → φ j x y → φ j x' y
  right : ∀ j x y y', y ≤ y' → φ j x y' → φ j x y

variable {B L φ}

lemma Mono.anti (h : Mono φ) (j : Fin r) (x : ℤ) : ∀ u u', u ≤ u' → φ j x (x + u') → φ j x (x + u) :=
  fun _ _ hu => h.right j x _ _ (by omega)

lemma Mono.anti_back (h : Mono φ) (j : Fin r) : ∀ u u', u ≤ u' → φ j (-u') 0 → φ j (-u) 0 :=
  fun _ _ hu => h.left j _ _ 0 (by omega)

lemma cut_iff (h : Mono φ) (j : Fin r) (x s : ℤ) : s ≤ x + cut B L φ j x ↔ s ≤ x - B ∨ (s ≤ x + L ∧ φ j x s) := by
  have h1 : -(B : ℤ) ≤ cut B L φ j x := cnt_ge
  have h2 : cut B L φ j x ≤ L := cnt_le
  by_cases c1 : s ≤ x - B
  · simp only [c1, true_or, iff_true]; omega
  by_cases c2 : s ≤ x + L
  · have := cnt_iff (B := B) (L := L) (h.anti j x) (u := s - x) (by omega) (by omega)
    rw [show x + (s - x) = s by ring] at this
    simp only [c1, c2, true_and, false_or, this]
    unfold cut; omega
  · simp only [c1, c2, false_and, or_false, iff_false]; omega

lemma cut_mono (h : Mono φ) (j : Fin r) {x x' : ℤ} (hx : x ≤ x') : x + cut B L φ j x ≤ x' + cut B L φ j x' := by
  rw [cut_iff h]
  rcases (cut_iff (B := B) (L := L) h j x _).1 le_rfl with h1 | ⟨h1, h2⟩
  · left; omega
  · right; exact ⟨by omega, h.left _ _ _ _ hx h2⟩

lemma pos_le (c : Fin r) (k : ℕ) : pos B L φ c k ≤ k * L := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    have : cut B L φ (c + (k : Fin r)) (pos B L φ c k) ≤ L := cnt_le
    simp only [pos]; push_cast; linarith

lemma pos_ge (c : Fin r) (k : ℕ) : -(k * B : ℤ) ≤ pos B L φ c k := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    have : -(B : ℤ) ≤ cut B L φ (c + (k : Fin r)) (pos B L φ c k) := cnt_ge
    simp only [pos]; push_cast; linarith

lemma pos_up (h : Mono φ) (c : Fin r) {k : ℕ} {t : ℤ} (ht : 1 ≤ t) (hB : 1 ≤ B) (hk : k * t ≤ pos B L φ c k) (hk0 : 0 < k) :
    ∃ m < k, φ (c + (m : Fin r)) (m * t) ((m + 1) * t) := by
  by_contra hc; push Not at hc
  have : ∀ m ≤ k, 1 ≤ m → pos B L φ c m < m * t := by
    have key : ∀ m < k, pos B L φ c m ≤ m * t → pos B L φ c (m + 1) < (m + 1) * t := by
      intro m hm h1
      by_contra h2; push Not at h2
      have h3 := h2.trans (cut_mono (B := B) (L := L) h (c + (m : Fin r)) h1)
      rcases (cut_iff h _ _ _).1 h3 with h4 | ⟨-, h4⟩
      · have : (1 : ℤ) ≤ B := by exact_mod_cast hB
        linarith
      · exact hc m hm h4
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm _
      push_cast
      refine key m (by omega) ?_
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp [pos]
      · exact (ih (by omega) h0).le
  exact absurd hk (not_le.2 (this k le_rfl hk0))

lemma pos_down (h : Mono φ) (c : Fin r) {k : ℕ} {t : ℤ} (ht : 0 ≤ t) (hk : pos B L φ c k < -(k * t)) :
    ∃ m < k, ¬ φ (c + (m : Fin r)) (-(m * t)) (-((m + 1) * t)) := by
  by_contra hc; push Not at hc
  have : ∀ m ≤ k, -(m * t) ≤ pos B L φ c m := by
    intro m
    induction m with
    | zero => simp [pos]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      refine le_trans ?_ (cut_mono (B := B) (L := L) h (c + (m : Fin r)) h1)
      rw [cut_iff h]; push_cast
      by_cases h2 : -((m + 1) * t) ≤ -(m * t) - B
      · left; exact h2
      · right; exact ⟨by linarith [Int.natCast_nonneg L], hc m (by omega)⟩
  exact absurd (this k le_rfl) (not_le.2 hk)

/-- **The composition of `r - 1` cutoffs stays below the backward cutoff of the last row.** -/
theorem pos_le_back (h : Mono φ) (hB : B = (r - 1) * L) (hr : 2 ≤ r) (c : Fin r)
    (hf : ¬ ∃ x : Fin r → ℤ, ∀ j, φ j (x (j - 1)) (x j)) : pos B L φ c (r - 1) ≤ back B L φ (c - 1) := by
  by_contra hc; push Not at hc
  have ge : -(L : ℤ) ≤ back B L φ (c - 1) := by unfold back; have := cnt_le (B := B) (L := L) (ψ := fun u => φ (c - 1) (-u) 0); omega
  have hp := pos_le (B := B) (L := L) (φ := φ) c (r - 1)
  have hBZ : (B : ℤ) = ((r - 1 : ℕ) : ℤ) * L := by rw [hB]; push_cast; ring
  have last : φ (c - 1) (pos B L φ c (r - 1)) 0 := by
    refine h.left _ _ _ _ hc.le ?_
    have h1 : -(B : ℤ) < cnt B L fun u => φ (c - 1) (-u) 0 := by unfold back at hc; omega
    have := (cnt_iff (B := B) (L := L) (h.anti_back (c - 1)) h1 cnt_le).2 le_rfl
    exact this
  have step : ∀ k < r - 1, φ (c + (k : Fin r)) (pos B L φ c k) (pos B L φ c (k + 1)) := by
    intro k hk
    rcases (cut_iff (B := B) (L := L) h (c + (k : Fin r)) (pos B L φ c k) _).1 le_rfl with h1 | ⟨-, h1⟩
    · exfalso
      -- a dummy step
      have key : ∀ m, k + 1 ≤ m → m ≤ r - 1 → pos B L φ c m ≤ (m - 1) * L - B := by
        intro m h2
        induction m, h2 using Nat.le_induction with
        | base =>
          intro _
          have := pos_le (B := B) (L := L) (φ := φ) c k
          simp only [pos]; push_cast; linarith
        | succ m hm ih =>
          intro h3
          have h4 := ih (by omega)
          have : cut B L φ (c + (m : Fin r)) (pos B L φ c m) ≤ L := cnt_le
          simp only [pos]; push_cast; linarith
      have := key (r - 1) (by omega) le_rfl
      rw [hBZ] at this
      linarith
    · exact h1
  apply hf
  have hval : ∀ k < r, ((k : Fin r)).val = k := fun k hk => by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
  have hlast : ((r - 1 : ℕ) : Fin r) = -1 := by
    have : ((r - 1 : ℕ) : Fin r) + 1 = 0 := by
      have e : ((r - 1 : ℕ) : Fin r) + 1 = ((r - 1 + 1 : ℕ) : Fin r) := by push_cast; rfl
      rw [e, Nat.sub_add_cancel (by omega)]; simp
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨fun j => if j = c - 1 then 0 else pos B L φ c ((j - c).val + 1), fun j => ?_⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k < r, j = c + (k : Fin r) := ⟨(j - c).val, (j - c).2, by rw [Fin.cast_val_eq_self]; ring⟩
  have e1 : ∀ k < r, (c + (k : Fin r) = c - 1 ↔ k = r - 1) := by
    intro k hk
    rw [sub_eq_add_neg, add_right_inj, ← hlast]
    constructor
    · intro h; have := congrArg Fin.val h; rwa [hval k hk, hval _ (by omega)] at this
    · rintro rfl; rfl
  have e2 : (if c + (k : Fin r) - 1 = c - 1 then 0 else pos B L φ c ((c + (k : Fin r) - 1 - c).val + 1)) = pos B L φ c k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp [pos]
    · have e3 : c + (k : Fin r) - 1 = c + ((k - 1 : ℕ) : Fin r) := by
        rw [Nat.cast_sub h0]; push_cast; ring
      rw [e3, ite_eq_right (by rw [e1 _ (by omega)]; omega), add_sub_cancel_left, hval _ (by omega), Nat.sub_add_cancel h0]
  beta_reduce
  rw [e2]
  by_cases hl : k = r - 1
  · rw [ite_eq_left ((e1 k hk).2 hl), hl, hlast, ← sub_eq_add_neg]; exact last
  · rw [ite_eq_right (by rw [e1 k hk]; exact hl), add_sub_cancel_left, hval k hk]; exact step k (by omega)

end flow

end Packets
