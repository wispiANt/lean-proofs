module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Langford-type sequences

A Langford-type sequence of defect `d` and order `m` on a position set `P` is a choice of a first
position `a i` for every difference `i ∈ [d, d+m)` such that the `2m` positions `a i` and `a i + i`
are exactly the elements of `P` (and `P` has `2m` elements, so no position is used twice;
`Fills.injOn` proves this).

* perfect (Simpson): `P = [1, 2m]`;
* hooked (Simpson): `P = [1, 2m+1] \ {2m}`;
* `k`-extended (Linek–Mor): `P = [1, 2m+1] \ {k}`.
-/

namespace Alspach.Langford

/-- The pairs `(a i, a i + i)`, `d ≤ i < d + m`, partition the position set `P`. -/
def Fills (d m : ℕ) (a : ℕ → ℕ) (P : Finset ℕ) : Prop :=
  P.card = 2 * m ∧ ∀ p, p ∈ P ↔ ∃ i, d ≤ i ∧ i < d + m ∧ (a i = p ∨ a i + i = p)

/-- Perfect Langford sequence of defect `d` and order `m`: `[1, 2m]` into differences `d, …, d+m-1`. -/
def Perfect (d m : ℕ) : Prop := ∃ a, Fills d m a (Finset.Icc 1 (2 * m))

/-- Hooked Langford sequence: `[1, 2m+1] \ {2m}` into differences `d, …, d+m-1`. -/
def Hooked (d m : ℕ) : Prop := ∃ a, Fills d m a ((Finset.Icc 1 (2 * m + 1)).erase (2 * m))

/-- `k`-extended Langford sequence: `[1, 2m+1] \ {k}` into differences `d, …, d+m-1`. -/
def Extended (d m k : ℕ) : Prop := ∃ a, Fills d m a ((Finset.Icc 1 (2 * m + 1)).erase k)

/-- The position of end `q.2` (false: first, true: second) of difference `q.1`. -/
def endPos (a : ℕ → ℕ) (q : ℕ × Bool) : ℕ := if q.2 then a q.1 + q.1 else a q.1

theorem Fills.image_eq {d m : ℕ} {a : ℕ → ℕ} {P : Finset ℕ} (h : Fills d m a P) :
    ((Finset.Ico d (d + m)) ×ˢ (Finset.univ : Finset Bool)).image (endPos a) = P := by
  ext p
  rw [h.2 p]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true,
    Prod.exists, endPos]
  constructor
  · rintro ⟨i, x, ⟨h1, h2⟩, h3⟩
    cases x
    · exact ⟨i, h1, h2, Or.inl (by simpa using h3)⟩
    · exact ⟨i, h1, h2, Or.inr (by simpa using h3)⟩
  · rintro ⟨i, h1, h2, h3 | h3⟩
    · exact ⟨i, false, ⟨h1, h2⟩, by simpa using h3⟩
    · exact ⟨i, true, ⟨h1, h2⟩, by simpa using h3⟩

/-- Faithfulness: the `2m` ends are pairwise distinct, so `Fills` is a genuine partition of `P`
into pairs with differences `d, …, d+m-1`. -/
theorem Fills.injOn {d m : ℕ} {a : ℕ → ℕ} {P : Finset ℕ} (h : Fills d m a P) :
    Set.InjOn (endPos a) ↑((Finset.Ico d (d + m)) ×ˢ (Finset.univ : Finset Bool)) := by
  rw [← Finset.card_image_iff, h.image_eq, h.1, Finset.card_product]
  simp
  omega

theorem Fills.shift {d m : ℕ} {a : ℕ → ℕ} {P : Finset ℕ} (h : Fills d m a P) (c : ℕ) :
    Fills d m (fun i => a i + c) (P.image (· + c)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective c), h.1]
  · intro p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, h1, h2, h3⟩ := (h.2 q).1 hq
      exact ⟨i, h1, h2, by omega⟩
    · rintro ⟨i, h1, h2, h3 | h3⟩
      · exact ⟨a i, (h.2 _).2 ⟨i, h1, h2, Or.inl rfl⟩, h3⟩
      · exact ⟨a i + i, (h.2 _).2 ⟨i, h1, h2, Or.inr rfl⟩, by omega⟩

/-- Joining a block with differences `[d, d+m₁)` and a block with differences `[d+m₁, d+m₁+m₂)`
on disjoint position sets. -/
theorem Fills.append {d m₁ m₂ : ℕ} {a₁ a₂ : ℕ → ℕ} {P₁ P₂ : Finset ℕ} (h₁ : Fills d m₁ a₁ P₁)
    (h₂ : Fills (d + m₁) m₂ a₂ P₂) (hd : Disjoint P₁ P₂) :
    Fills d (m₁ + m₂) (fun i => if i < d + m₁ then a₁ i else a₂ i) (P₁ ∪ P₂) := by
  refine ⟨by rw [Finset.card_union_of_disjoint hd, h₁.1, h₂.1]; ring, ?_⟩
  intro p
  rw [Finset.mem_union, h₁.2, h₂.2]
  constructor
  · rintro (⟨i, hi1, hi2, h⟩ | ⟨i, hi1, hi2, h⟩)
    · exact ⟨i, hi1, by omega, by simp only [hi2, ↓reduceIte]; exact h⟩
    · exact ⟨i, by omega, by omega, by
        simp only [show ¬ (i < d + m₁) by omega, ↓reduceIte]; exact h⟩
  · rintro ⟨i, hi1, hi2, h⟩
    by_cases hc : i < d + m₁
    · simp only [hc, ↓reduceIte] at h
      exact Or.inl ⟨i, hi1, hc, h⟩
    · simp only [hc, ↓reduceIte] at h
      exact Or.inr ⟨i, by omega, by omega, h⟩

/-- Pointwise criterion for `Fills` on `[1, N]`, `N = 2m`. -/
theorem fills_Icc_of {d m N : ℕ} {a : ℕ → ℕ} (hN : N = 2 * m)
    (fwd : ∀ i, d ≤ i → i < d + m → 1 ≤ a i ∧ a i + i ≤ N)
    (bwd : ∀ p, 1 ≤ p → p ≤ N → ∃ i, d ≤ i ∧ i < d + m ∧ (a i = p ∨ a i + i = p)) :
    Fills d m a (Finset.Icc 1 N) := by
  refine ⟨by simp [hN], fun p => ?_⟩
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact bwd p h1 h2
  · rintro ⟨i, h1, h2, h3 | h3⟩ <;> have := fwd i h1 h2 <;> omega

/-! ## Finite certificates: a list of first positions, checked by the kernel -/

/-- The ends used by the list `L` of first positions for differences `i, i+1, …`. -/
def endsList : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: L => x :: (x + i) :: endsList (i + 1) L

theorem endsList_length (i : ℕ) (L : List ℕ) : (endsList i L).length = 2 * L.length := by
  induction L generalizing i with
  | nil => rfl
  | cons x L ih => simp only [endsList, List.length_cons, ih]; ring

theorem mem_endsList (i : ℕ) (L : List ℕ) (p : ℕ) :
    p ∈ endsList i L ↔ ∃ k, k < L.length ∧ (L.getD k 0 = p ∨ L.getD k 0 + (i + k) = p) := by
  induction L generalizing i with
  | nil => simp [endsList]
  | cons x L ih =>
    simp only [endsList, List.mem_cons, ih, List.length_cons]
    constructor
    · rintro (h | h | ⟨k, hk, h⟩)
      · exact ⟨0, by omega, Or.inl (by simp [h])⟩
      · exact ⟨0, by omega, Or.inr (by simp [h])⟩
      · refine ⟨k + 1, by omega, ?_⟩
        simp only [List.getD_cons_succ]
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [← h]; ring)
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => simp at h; rcases h with h | h <;> [exact Or.inl h.symm; exact Or.inr (Or.inl (by omega))]
      | succ k =>
        simp only [List.getD_cons_succ] at h
        refine Or.inr (Or.inr ⟨k, by omega, ?_⟩)
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [← h]; ring)

/-- Boolean distinctness test (kernel-friendly). -/
def distinct : List ℕ → Bool
  | [] => true
  | x :: L => !(L.contains x) && distinct L

theorem nodup_of_distinct : ∀ L : List ℕ, distinct L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_distinct L h.2⟩
    have h1 := h.1
    simp [hx] at h1

/-- Certificate check for position set `[1, N] \ {k}` (`k = 0`: no hole). -/
def check (d N k : ℕ) (L : List ℕ) : Bool :=
  (endsList d L).all (fun p => decide (1 ≤ p) && decide (p ≤ N) && decide (p ≠ k)) &&
    distinct (endsList d L)

theorem fills_of_check {d N k : ℕ} {L : List ℕ} (h : check d N k L = true)
    (hP : ((Finset.Icc 1 N).erase k).card = 2 * L.length) :
    Fills d L.length (fun i => L.getD (i - d) 0) ((Finset.Icc 1 N).erase k) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hall, hd⟩ := h
  have hnd := nodup_of_distinct _ hd
  have hsub : (endsList d L).toFinset ⊆ (Finset.Icc 1 N).erase k := by
    intro p hp
    have := hall p (List.mem_toFinset.1 hp)
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have heq : (endsList d L).toFinset = (Finset.Icc 1 N).erase k := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hnd, endsList_length, hP]
  refine ⟨hP, fun p => ?_⟩
  rw [← heq, List.mem_toFinset, mem_endsList]
  constructor
  · rintro ⟨k', hk, h⟩
    refine ⟨d + k', by omega, by omega, ?_⟩
    simpa using h
  · rintro ⟨i, h1, h2, h⟩
    refine ⟨i - d, by omega, ?_⟩
    have e : d + (i - d) = i := by omega
    rw [e]
    exact h

theorem perfect_of_check {d m : ℕ} {L : List ℕ} (hm : L.length = m)
    (h : check d (2 * m) 0 L = true) : Perfect d m := by
  subst hm
  have e : (Finset.Icc 1 (2 * L.length)).erase 0 = Finset.Icc 1 (2 * L.length) := by
    ext p; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  refine ⟨_, e ▸ fills_of_check h (by rw [e]; simp)⟩

theorem extended_of_check {d m k : ℕ} {L : List ℕ} (hm : L.length = m) (hk : 1 ≤ k ∧ k ≤ 2 * m + 1)
    (h : check d (2 * m + 1) k L = true) : Extended d m k := by
  subst hm
  refine ⟨_, fills_of_check h ?_⟩
  rw [Finset.card_erase_of_mem (by simp; omega)]
  simp

theorem hooked_of_check {d m : ℕ} {L : List ℕ} (hm : L.length = m) (hm1 : 1 ≤ m)
    (h : check d (2 * m + 1) (2 * m) L = true) : Hooked d m :=
  extended_of_check hm (by omega) h

theorem Hooked.extended {d m : ℕ} (h : Hooked d m) : Extended d m (2 * m) := h

/-! ## Joining a large-defect perfect block to a small base -/

/-- A perfect block of differences `[d, d+m₁)` followed by one of `[d+m₁, d+m₁+m₂)`. -/
theorem Perfect.append {d m₁ m₂ : ℕ} (h₁ : Perfect d m₁) (h₂ : Perfect (d + m₁) m₂) :
    Perfect d (m₁ + m₂) := by
  obtain ⟨a₁, f₁⟩ := h₁
  obtain ⟨a₂, f₂⟩ := h₂
  have f₂' := f₂.shift (2 * m₁)
  have hd : Disjoint (Finset.Icc 1 (2 * m₁)) ((Finset.Icc 1 (2 * m₂)).image (· + 2 * m₁)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_Icc, Finset.mem_image] at hp hq
    obtain ⟨q, hq, rfl⟩ := hq
    omega
  have e : Finset.Icc 1 (2 * m₁) ∪ (Finset.Icc 1 (2 * m₂)).image (· + 2 * m₁) =
      Finset.Icc 1 (2 * (m₁ + m₂)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (h | ⟨q, hq, rfl⟩) <;> omega
    · intro h
      by_cases hp : p ≤ 2 * m₁
      · exact Or.inl ⟨h.1, hp⟩
      · exact Or.inr ⟨p - 2 * m₁, by omega, by omega⟩
  exact ⟨_, e ▸ f₁.append f₂' hd⟩

/-- An extended block of differences `[d, d+m₁)` with hole `k`, placed after a perfect block of
differences `[d+m₁, d+m₁+m₂)`: the hole moves to `k + 2m₂`. -/
theorem Extended.append_perfect {d m₁ m₂ k : ℕ} (h₁ : Extended d m₁ k) (hk : 1 ≤ k ∧ k ≤ 2 * m₁ + 1)
    (h₂ : Perfect (d + m₁) m₂) : Extended d (m₁ + m₂) (k + 2 * m₂) := by
  obtain ⟨a₁, f₁⟩ := h₁
  obtain ⟨a₂, f₂⟩ := h₂
  have f₁' := f₁.shift (2 * m₂)
  have hd : Disjoint (((Finset.Icc 1 (2 * m₁ + 1)).erase k).image (· + 2 * m₂))
      (Finset.Icc 1 (2 * m₂)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_erase] at hp hq
    obtain ⟨q, hq, rfl⟩ := hp
    omega
  have e : ((Finset.Icc 1 (2 * m₁ + 1)).erase k).image (· + 2 * m₂) ∪ Finset.Icc 1 (2 * m₂) =
      (Finset.Icc 1 (2 * (m₁ + m₂) + 1)).erase (k + 2 * m₂) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (⟨q, hq, rfl⟩ | h) <;> omega
    · intro h
      by_cases hp : p ≤ 2 * m₂
      · exact Or.inr ⟨by omega, hp⟩
      · exact Or.inl ⟨p - 2 * m₂, ⟨by omega, by omega, by omega⟩, by omega⟩
  exact ⟨_, e ▸ f₁'.append f₂ hd⟩

theorem Hooked.append_perfect {d m₁ m₂ : ℕ} (h₁ : Hooked d m₁) (hm : 1 ≤ m₁)
    (h₂ : Perfect (d + m₁) m₂) : Hooked d (m₁ + m₂) := by
  have := Extended.append_perfect (Hooked.extended h₁) (by omega) h₂
  have e : 2 * m₁ + 2 * m₂ = 2 * (m₁ + m₂) := by ring
  rw [e] at this
  exact this

end Alspach.Langford
