module

public import ArStar.Average

@[expose] public section

/-! A sufficient condition for the inequality in one cyclic order, by counting arcs of each size. -/

namespace ArStar

open Finset

variable {n : ℕ}

/-- The arcs cross: not disjoint and not nested. -/
def Crossing (A : ℕ → Finset (Fin n)) (i j : ℕ) : Prop :=
  ¬ Disjoint (A i) (A j) ∧ ¬ A i ⊆ A j ∧ ¬ A j ⊆ A i

lemma Crossing.symm {A : ℕ → Finset (Fin n)} {i j : ℕ} (h : Crossing A i j) : Crossing A j i :=
  ⟨fun h' => h.1 h'.symm, h.2.2, h.2.1⟩

lemma exists_start (J : Finset ℕ) (A : ℕ → Finset (Fin n)) (hA : ∀ j ∈ J, IsArc (A j)) (hn : 0 < n) :
    ∃ s : ℕ → Fin n, ∀ j ∈ J, A j = arc (s j) (A j).card := by
  have : ∀ j, ∃ s : Fin n, j ∈ J → A j = arc s (A j).card := by
    intro j
    by_cases h : j ∈ J
    · obtain ⟨s, hs⟩ := hA j h; exact ⟨s, fun _ => hs⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' h⟩
  choose s hs using this
  exact ⟨s, hs⟩

lemma crossing_card {k : ℕ} (hk : 2 * k < n) (J : Finset ℕ) (A : ℕ → Finset (Fin n))
    (hA : ∀ j ∈ J, IsArc (A j) ∧ 0 < (A j).card ∧ (A j).card ≤ k)
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Crossing A i j) {z : ℕ} (hz : z ∈ J)
    (hmin : ∀ j ∈ J, (A z).card ≤ (A j).card) : J.card ≤ (A z).card := by
  obtain ⟨s, hs⟩ := exists_start J A (fun j hj => (hA j hj).1) (by omega)
  refine cross_card hk J s (fun j => (A j).card) (fun j hj => (hA j hj).2.1)
    (fun j hj => (hA j hj).2.2) ?_ ?_ hz hmin
  · intro i hi j hj hij; rw [← hs i hi, ← hs j hj]; exact (hc i hi j hj hij).1
  · intro i hi j hj hij; rw [← hs i hi, ← hs j hj]; exact (hc i hi j hj hij).2.1

lemma crossing_sum {k : ℕ} (hk : 2 * k < n) (J : Finset ℕ) (A : ℕ → Finset (Fin n))
    (hA : ∀ j ∈ J, IsArc (A j) ∧ 0 < (A j).card ∧ (A j).card ≤ k)
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Crossing A i j) : ∑ j ∈ J, (1 : ℚ) / (A j).card ≤ 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  obtain ⟨s, hs⟩ := exists_start J A (fun j hj => (hA j hj).1) (by omega)
  refine cross_sum hk J s (fun j => (A j).card) (fun j hj => (hA j hj).2.1)
    (fun j hj => (hA j hj).2.2) ?_ ?_
  · intro i hi j hj hij; rw [← hs i hi, ← hs j hj]; exact (hc i hi j hj hij).1
  · intro i hi j hj hij; rw [← hs i hi, ← hs j hj]; exact (hc i hi j hj hij).2.1

/-- An arc that crosses `E` contains the first or the last point of `E`. -/
lemma cross_end {E : Finset (Fin n)} (hE : IsArc E) (h0 : 0 < E.card) (hEn : E.card ≤ n) :
    ∃ x y : Fin n, ∀ A : Finset (Fin n), IsArc A → A.card ≤ n → ¬ Disjoint A E → ¬ A ⊆ E →
      x ∈ A ∨ y ∈ A := by
  obtain ⟨t, ht⟩ := hE
  obtain ⟨y, hy⟩ := exists_pos t (show E.card - 1 < n by omega)
  refine ⟨t, y, ?_⟩
  rintro A ⟨s, hs⟩ hAn hd hn
  rw [hs, mem_arc, mem_arc]
  set a := A.card
  set b := E.card
  rw [hs, ht] at hd hn
  have e1 := pos_add s t s
  rw [pos_self] at e1
  have l1 := pos_lt s t
  have l2 := pos_lt t s
  rcases Nat.lt_or_ge (pos t s) b with h | h
  · right
    by_contra hcon
    apply hn
    intro x hx
    rw [mem_arc] at hx ⊢
    have := pos_add t s x
    have := pos_add t s y
    have := pos_lt t x
    have := pos_lt s y
    omega
  · left
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨x, hx1, hx2⟩ := hd
    rw [mem_arc] at hx1 hx2
    have := pos_add t s x
    have := pos_add s t x
    have := pos_lt t x
    have := pos_lt s x
    omega

/-! ### The condition -/

section
variable (k : ℕ) (w : ℕ → ℚ) (muT muB : ℕ → ℚ)

/-- Tops that an arc of size `a` may fail to cross. -/
def aT (a t : ℕ) : ℕ := if 2 * a ≤ k + 1 then t else 0

/-- Arcs with size between `n/3` and `k` that an arc of size `a` may fail to cross. -/
def aB (a b : ℕ) : ℕ := if 2 * a + (2 * k + 1) / 3 + 1 ≤ 2 * k + 1 ∨ 2 * a < k then b else 0

/-- Smallest penalty of an arc of size `a`. -/
def pen (a t b : ℕ) : ℚ :=
  if muT a ≤ muB a then
    muT a * (min (t + b - (a - 1)) (aT k a t) : ℕ) + muB a * (t + b - (a - 1) - aT k a t : ℕ)
  else muB a * (min (t + b - (a - 1)) (aB k a b) : ℕ) + muT a * (t + b - (a - 1) - aB k a b : ℕ)

/-- Value of an arc of size `a`. -/
def val (a t b : ℕ) : ℚ := w a * (1 - pen k muT muB a t b)

/-- Largest possible number of arcs of size `a`. -/
def cap (a t b : ℕ) : ℕ :=
  if aT k a t + aB k a b < t + b - (a - 1) then 0
  else if (t - aT k a t) + (b - aB k a b) = 0 then 2 * k - t - b
  else min (2 * k - t - b) (2 * (a - ((t - aT k a t) + (b - aB k a b))))

/-- Bound for the arcs with size between `n/3` and `k`. -/
def bigV (G : ℚ) (t b : ℕ) : ℚ := min (G * (1 - t / k)) (b * w (k - 1))

/-- Multiplier of the constraint on the total number of arcs. -/
def beta (a t b : ℕ) : ℚ := if a = 0 then 0 else max 0 (val k w muT muB a t b)

/-- The condition. -/
def Check (g G B : ℚ) : Prop :=
  ∀ t ∈ range (k + 1), ∀ b ∈ range (k + 1), b * k ≤ (k - t) * (k - 1) → ∃ a0 ∈ range (k + 1),
    bigV k w G t b +
      ∑ a ∈ Icc 2 ((2 * k + 1) / 3),
        (cap k a t b : ℚ) * max (val k w muT muB a t b - beta k w muT muB a0 t b) 0 +
      beta k w muT muB a0 t b * (2 * k - t - b : ℕ) ≤ g * B * (1 - t / k)

instance (g G B : ℚ) : Decidable (Check k w muT muB g G B) := by unfold Check; infer_instance

/-- Penalties. -/
def lamP (a e : ℕ) : ℚ :=
  if 3 * a ≤ 2 * k + 1 ∧ 2 * k + 1 < 3 * e then w a * (if e = k then muT a else muB a) else 0

end

lemma pen_le {k a t b i j : ℕ} {muT muB : ℕ → ℚ} (h1 : 0 ≤ muT a) (h2 : 0 ≤ muB a)
    (hi : i ≤ aT k a t) (hj : j ≤ aB k a b) (hij : t + b - (a - 1) ≤ i + j) :
    pen k muT muB a t b ≤ muT a * i + muB a * j := by
  unfold pen
  set N := t + b - (a - 1)
  split_ifs with h
  · by_cases hN : N ≤ aT k a t
    · rw [min_eq_left hN, Nat.sub_eq_zero_of_le hN]
      have : (N : ℚ) ≤ i + j := by exact_mod_cast hij
      have hj0 : (0 : ℚ) ≤ j := by positivity
      rw [Nat.cast_zero]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 this), mul_nonneg (sub_nonneg.2 h) hj0]
    · push Not at hN
      rw [min_eq_right hN.le, Nat.cast_sub hN.le]
      have a1 : (N : ℚ) ≤ i + j := by exact_mod_cast hij
      have a2 : (i : ℚ) ≤ aT k a t := by exact_mod_cast hi
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 a2), mul_nonneg h2 (sub_nonneg.2 a1)]
  · push Not at h
    by_cases hN : N ≤ aB k a b
    · rw [min_eq_left hN, Nat.sub_eq_zero_of_le hN]
      have : (N : ℚ) ≤ i + j := by exact_mod_cast hij
      have hj0 : (0 : ℚ) ≤ i := by positivity
      rw [Nat.cast_zero]
      nlinarith [mul_nonneg h2 (sub_nonneg.2 this), mul_nonneg (sub_nonneg.2 h.le) hj0]
    · push Not at hN
      rw [min_eq_right hN.le, Nat.cast_sub hN.le]
      have a1 : (N : ℚ) ≤ i + j := by exact_mod_cast hij
      have a2 : (j : ℚ) ≤ aB k a b := by exact_mod_cast hj
      nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 a2), mul_nonneg h1 (sub_nonneg.2 a1)]

lemma choose_mono_left {N a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ N) : N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb' ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma wt_eq {k a : ℕ} (ha : 1 ≤ a) : wt k a = (2 * k).choose (a - 1) / a := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (2 * k) a
  unfold wt
  have h' : ((2 * k + 1 : ℕ) : ℚ) * (2 * k).choose a = (2 * k + 1).choose (a + 1) * (a + 1 : ℕ) := by
    exact_mod_cast h
  rw [div_eq_div_iff (by positivity) (by positivity), Nat.add_sub_cancel]
  push_cast at h' ⊢
  linarith

lemma wt_pos {k a : ℕ} (ha : a ≤ 2 * k + 1) : 0 < wt k a := by
  have := Nat.choose_pos ha
  unfold wt; positivity

lemma wt_top {k : ℕ} (hk : 1 ≤ k) : wt k k = (2 * k).choose (k + 1) / k := by
  rw [wt_eq hk, ← Nat.choose_symm (n := 2 * k) (k := k - 1) (by omega)]
  congr 3; omega

lemma wt_le_big {k a : ℕ} (ha : 1 ≤ a) (hak : a < k) : wt k a ≤ (2 * k).choose (k - 2) * (1 / a) := by
  rw [wt_eq ha, mul_one_div]
  have : (2 * k).choose (a - 1) ≤ (2 * k).choose (k - 2) := choose_mono_left (by omega) (by omega)
  gcongr

lemma wt_le_pred {k a : ℕ} (hak : a < k) : wt k a ≤ wt k (k - 1) := by
  have : (2 * k + 1).choose a ≤ (2 * k + 1).choose (k - 1) := choose_mono_left (by omega) (by omega)
  unfold wt; gcongr

end ArStar
