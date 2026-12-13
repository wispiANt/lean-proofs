module

public import Alspach.BM357

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Lemmas 3.5-3.7 for all `x`, from Langford sequences

A (hooked) Langford sequence of order `m` and defect `d` is given by its positions: the two copies
of `d + k` (`k < m`) sit at `pos k` and `pos k + d + k`; all `2m` positions are distinct and fill
`[1, 2m]` (Langford) or `[1, 2m + 1] \ {2m}` (hooked). This is BM §2, conditions (1)-(3).

`SimpsonLangford`, `SimpsonHooked`: the existence half of Simpson 1983 (BM Theorem 2.1), taken as
named hypotheses (not proved here).

Proved: a (hooked) Langford sequence gives the triples `{d + k, m + d - 1 + pos k, sum}`, which
partition `{d, ..., d + 3m - 1}` (resp. `{d, ..., d + 3m} \ {d + 3m - 1}`) (`triples_of_pos`), and
hence BM Lemmas 3.5, 3.6, 3.7 for every `x` (`bm_lemma_3_5`, `bm_lemma_3_6`, `bm_lemma_3_7`).
-/

namespace Alspach
namespace BMDT

open Finset

/-- A Langford sequence of order `m`, defect `d`, by positions. -/
def IsLangford (m d : ℕ) (pos : ℕ → ℕ) : Prop :=
  (∀ k < m, 1 ≤ pos k ∧ pos k + d + k ≤ 2 * m) ∧
  (∀ k < m, ∀ l < m, pos k = pos l → k = l) ∧
  (∀ k < m, ∀ l < m, pos k + d + k = pos l + d + l → k = l) ∧
  (∀ k < m, ∀ l < m, pos k ≠ pos l + d + l)

/-- A hooked Langford sequence of order `m`, defect `d` (length `2m + 1`, position `2m` empty). -/
def IsHookedLangford (m d : ℕ) (pos : ℕ → ℕ) : Prop :=
  (∀ k < m, 1 ≤ pos k ∧ pos k + d + k ≤ 2 * m + 1 ∧ pos k ≠ 2 * m ∧ pos k + d + k ≠ 2 * m) ∧
  (∀ k < m, ∀ l < m, pos k = pos l → k = l) ∧
  (∀ k < m, ∀ l < m, pos k + d + k = pos l + d + l → k = l) ∧
  (∀ k < m, ∀ l < m, pos k ≠ pos l + d + l)

/-- **Simpson 1983 (BM Theorem 2.1), Langford half, sufficiency.** Assumed, not proved. -/
def SimpsonLangford : Prop :=
  ∀ m d : ℕ, 1 ≤ d → 2 * d ≤ m + 1 →
    (((m % 4 = 0 ∨ m % 4 = 1) ∧ d % 2 = 1) ∨ ((m % 4 = 0 ∨ m % 4 = 3) ∧ d % 2 = 0)) →
    ∃ pos, IsLangford m d pos

/-- **Simpson 1983 (BM Theorem 2.1), hooked half, sufficiency.** The condition
`m (m - 2d + 1) + 2 ≥ 0` is written `2dm ≤ m (m + 1) + 2`. Assumed, not proved. -/
def SimpsonHooked : Prop :=
  ∀ m d : ℕ, 1 ≤ d → 2 * d * m ≤ m * (m + 1) + 2 →
    (((m % 4 = 2 ∨ m % 4 = 3) ∧ d % 2 = 1) ∨ ((m % 4 = 1 ∨ m % 4 = 2) ∧ d % 2 = 0)) →
    ∃ pos, IsHookedLangford m d pos

/-- The triples of a (hooked) Langford sequence: `(d + k, m + d - 1 + pos k)`. -/
def Tl (m d : ℕ) (pos : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range m).map (fun k => (d + k, m + d - 1 + pos k))

theorem dset_of_mem {T : List (ℕ × ℕ)} {p : ℕ × ℕ} {s : ℕ} (hp : p ∈ T) (hs : s ∈ tset p) :
    s ∈ dset T := by
  induction T with
  | nil => simp at hp
  | cons q T ih =>
    simp only [dset, Finset.mem_union]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl hs
    · exact Or.inr (ih hp)

/-- `2m` distinct positions in a set of at most `2m` elements fill it. -/
theorem cover {m d : ℕ} {pos : ℕ → ℕ} {Q : Finset ℕ} (hQ : Q.card ≤ 2 * m)
    (hin : ∀ k < m, pos k ∈ Q ∧ pos k + d + k ∈ Q)
    (h1 : ∀ k < m, ∀ l < m, pos k = pos l → k = l)
    (h2 : ∀ k < m, ∀ l < m, pos k + d + k = pos l + d + l → k = l)
    (h3 : ∀ k < m, ∀ l < m, pos k ≠ pos l + d + l) :
    ∀ q ∈ Q, ∃ k < m, pos k = q ∨ pos k + d + k = q := by
  have hA : ((Finset.range m).image pos).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl h
    exact h1 k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl) h
  have hB : ((Finset.range m).image (fun k => pos k + d + k)).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl h
    exact h2 k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl) h
  have hAB : Disjoint ((Finset.range m).image pos)
      ((Finset.range m).image (fun k => pos k + d + k)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨l, hl, hl'⟩ := hx'
    exact h3 k hk l hl hl'.symm
  have hsub : (Finset.range m).image pos ∪ (Finset.range m).image (fun k => pos k + d + k) ⊆ Q := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hin k hk).1
    · exact (hin k hk).2
  have hc : Q.card ≤ ((Finset.range m).image pos ∪
      (Finset.range m).image (fun k => pos k + d + k)).card := by
    rw [Finset.card_union_of_disjoint hAB, hA, hB]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  intro q hq
  rw [← heq] at hq
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · exact ⟨k, hk, Or.inl h⟩
  · exact ⟨k, hk, Or.inr h⟩

/-- The triples of a position map with values in `Q ⊆ [1, ∞)`. -/
theorem triples_of_pos {m d : ℕ} {pos : ℕ → ℕ} {Q : Finset ℕ} (hd : 1 ≤ d) (hQ : Q.card ≤ 2 * m)
    (hQ1 : ∀ q ∈ Q, 1 ≤ q) (hin : ∀ k < m, pos k ∈ Q ∧ pos k + d + k ∈ Q)
    (h1 : ∀ k < m, ∀ l < m, pos k = pos l → k = l)
    (h2 : ∀ k < m, ∀ l < m, pos k + d + k = pos l + d + l → k = l)
    (h3 : ∀ k < m, ∀ l < m, pos k ≠ pos l + d + l) :
    (∀ p ∈ Tl m d pos, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧
      ∃ q ∈ Q, p.1 + p.2 = m + d - 1 + q) ∧
    (Tl m d pos).Pairwise (fun p q => ∀ x ∈ tset p, x ∉ tset q) ∧
    (∀ s, s ∈ dset (Tl m d pos) ↔ (d ≤ s ∧ s < d + m) ∨ (m + d ≤ s ∧ s - (m + d - 1) ∈ Q)) := by
  have hp1 : ∀ k < m, 1 ≤ pos k := fun k hk => hQ1 _ (hin k hk).1
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Tl, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have := hp1 k hk
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega,
      pos k + d + k, (hin k hk).2, by simp only; omega⟩
  · refine (List.pairwise_map.2 ?_)
    refine List.pairwise_lt_range.imp_of_mem (fun {k l} hk hl hkl => ?_)
    rw [List.mem_range] at hk hl
    have e1 : pos k ≠ pos l := fun h => by have := h1 k hk l hl h; omega
    have e2 : pos k + d + k ≠ pos l + d + l := fun h => by have := h2 k hk l hl h; omega
    have e3 := h3 k hk l hl
    have e4 := h3 l hl k hk
    have := hp1 k hk
    have := hp1 l hl
    intro x hx hx'
    rcases mem_tset hx with rfl | rfl | rfl <;> rcases mem_tset hx' with h | h | h <;>
      simp only at h <;> omega
  · intro s
    constructor
    · intro hs
      obtain ⟨p, hp, hs⟩ := mem_dset hs
      simp only [Tl, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have := hp1 k hk
      rcases mem_tset hs with rfl | rfl | rfl
      · left; simp only; omega
      · right; simp only
        refine ⟨by omega, ?_⟩
        rw [show m + d - 1 + pos k - (m + d - 1) = pos k by omega]; exact (hin k hk).1
      · right; simp only
        refine ⟨by omega, ?_⟩
        rw [show d + k + (m + d - 1 + pos k) - (m + d - 1) = pos k + d + k by omega]
        exact (hin k hk).2
    · rintro (⟨h1s, h2s⟩ | ⟨h1s, h2s⟩)
      · have hk : s - d < m := by omega
        refine dset_of_mem (p := (d + (s - d), m + d - 1 + pos (s - d)))
          (List.mem_map.2 ⟨s - d, List.mem_range.2 hk, rfl⟩) ?_
        simp only [tset, Finset.mem_insert, Finset.mem_singleton]
        left; omega
      · obtain ⟨k, hk, h | h⟩ := cover hQ hin h1 h2 h3 _ h2s
        · refine dset_of_mem (p := (d + k, m + d - 1 + pos k))
            (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) ?_
          simp only [tset, Finset.mem_insert, Finset.mem_singleton]
          right; left; omega
        · refine dset_of_mem (p := (d + k, m + d - 1 + pos k))
            (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) ?_
          simp only [tset, Finset.mem_insert, Finset.mem_singleton]
          right; right; omega

theorem len_Tl (m d : ℕ) (pos : ℕ → ℕ) : (Tl m d pos).length = m := by simp [Tl]

/-- Data of a difference-triple partition: `x` triples, differences at most `top`, union `D`. -/
def DTP (x top : ℕ) (D : Finset ℕ) : Prop :=
  ∃ T : List (ℕ × ℕ), T.length = x ∧
    (∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ p.1 + p.2 ≤ top) ∧
    T.Pairwise (fun p q => ∀ y ∈ tset p, y ∉ tset q) ∧ dset T = D

/-- A Langford sequence of order `m ≥ 1` partitions `{d, ..., d + 3m - 1}`. -/
theorem dtp_langford {m d : ℕ} {pos : ℕ → ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hL : IsLangford m d pos) : DTP m (d + 3 * m - 1) (Finset.Icc d (d + 3 * m - 1)) := by
  obtain ⟨hr, h1, h2, h3⟩ := hL
  have hin : ∀ k < m, pos k ∈ Finset.Icc 1 (2 * m) ∧ pos k + d + k ∈ Finset.Icc 1 (2 * m) := by
    intro k hk
    have := hr k hk
    simp only [Finset.mem_Icc]; omega
  obtain ⟨a, b, c⟩ := triples_of_pos (Q := Finset.Icc 1 (2 * m)) hd (by simp)
    (fun q hq => (Finset.mem_Icc.1 hq).1) hin h1 h2 h3
  refine ⟨Tl m d pos, len_Tl _ _ _, fun p hp => ?_, b, ?_⟩
  · obtain ⟨x1, x2, x3, q, hq, hs⟩ := a p hp
    rw [Finset.mem_Icc] at hq
    exact ⟨x1, x2, x3, by omega⟩
  · ext s
    rw [c s, Finset.mem_Icc, Finset.mem_Icc]
    omega

/-- A hooked Langford sequence of order `m ≥ 1` partitions `{d, ..., d + 3m} \ {d + 3m - 1}`. -/
theorem dtp_hooked {m d : ℕ} {pos : ℕ → ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hL : IsHookedLangford m d pos) :
    DTP m (d + 3 * m) (Finset.Icc d (d + 3 * m) \ {d + 3 * m - 1}) := by
  obtain ⟨hr, h1, h2, h3⟩ := hL
  have hin : ∀ k < m, pos k ∈ Finset.Icc 1 (2 * m - 1) ∪ {2 * m + 1} ∧
      pos k + d + k ∈ Finset.Icc 1 (2 * m - 1) ∪ {2 * m + 1} := by
    intro k hk
    have := hr k hk
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  have hQ : (Finset.Icc 1 (2 * m - 1) ∪ {2 * m + 1}).card ≤ 2 * m := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Finset.card_singleton]; omega
  obtain ⟨a, b, c⟩ := triples_of_pos hd hQ (fun q hq => by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hq; omega) hin h1 h2 h3
  refine ⟨Tl m d pos, len_Tl _ _ _, fun p hp => ?_, b, ?_⟩
  · obtain ⟨x1, x2, x3, q, hq, hs⟩ := a p hp
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hq
    exact ⟨x1, x2, x3, by omega⟩
  · ext s
    rw [c s]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
    omega

variable {n : ℕ} [NeZero n]

/-- A triple partition of `D` plus a pair `{s, t}` making `E`. -/
theorem dtp_pair {x top s t : ℕ} {D E : Finset ℕ} (hP : DTP x top D) (htop : 2 * top < n)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≠ t) (hs2 : 2 * s < n) (ht2 : 2 * t < n)
    (hg : Nat.gcd (Nat.gcd s t) n = 1) (hsep : ∀ y ∈ D, y ∉ ({s, t} : Finset ℕ))
    (hE : D ∪ {s, t} = E) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n E) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  obtain ⟨T, hl, hT, hd, hD⟩ := hP
  subst hl
  rw [← hE, ← hD]
  refine dt_pair (fun p hp => ?_) (hd.imp (fun h => Finset.disjoint_left.2 h)) hs ht hst hs2 ht2
    hg (Finset.disjoint_left.2 (by rw [hD]; exact hsep))
  obtain ⟨a1, a2, a3, a4⟩ := hT p hp
  exact ⟨a1, a2, a3, by omega⟩

/-- Defect `d`, order `x`: Simpson gives a Langford or a hooked Langford sequence. -/
theorem lang_or_hooked (hL : SimpsonLangford) (hH : SimpsonHooked) {x d : ℕ} (hd : 1 ≤ d)
    (hx : ((x % 4 = 0 ∨ x % 4 = 1) ∧ d % 2 = 1 ∨ (x % 4 = 0 ∨ x % 4 = 3) ∧ d % 2 = 0) →
      2 * d ≤ x + 1)
    (hq : 2 * d * x ≤ x * (x + 1) + 2) :
    (∃ pos, IsLangford x d pos) ∨ (∃ pos, IsHookedLangford x d pos) := by
  by_cases h : (x % 4 = 0 ∨ x % 4 = 1) ∧ d % 2 = 1 ∨ (x % 4 = 0 ∨ x % 4 = 3) ∧ d % 2 = 0
  · exact Or.inl (hL x d hd (hx h) h)
  · exact Or.inr (hH x d hd hq (by omega))

theorem hq_of {x d : ℕ} (h : 2 * d ≤ x + 1) : 2 * d * x ≤ x * (x + 1) + 2 := by
  nlinarith [Nat.mul_le_mul_left x h]

theorem gcd_eq_one_of {s t : ℕ} (h : Nat.gcd s t = 1) : Nat.gcd (Nat.gcd s t) n = 1 := by
  rw [h, Nat.gcd_one_left]

theorem gcd_two_odd {a t : ℕ} (ht : t = a + 2) (hn : n % 2 = 1) : Nat.gcd (Nat.gcd a t) n = 1 := by
  subst ht
  have h2 : Nat.gcd a (a + 2) ∣ 2 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left a (a + 2))).1 (Nat.gcd_dvd_right a (a + 2))
  have h3 : Nat.gcd (Nat.gcd a (a + 2)) n ∣ 2 := (Nat.gcd_dvd_left _ _).trans h2
  have h4 : Nat.gcd (Nat.gcd a (a + 2)) n ∣ n := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
  · exact h
  · rw [h] at h4; omega

/-- **Lemma 3.5.** If `3x + 2 ≤ ⌊(n-1)/2⌋` (i.e. `6x + 4 < n`: BM's range `x ≤ ⌊(n-6)/6⌋`, plus
`x = ⌊n/6⌋` when `n ≡ 5 (mod 6)`), `⟨{1, ..., 3x + 2}⟩_n` decomposes into `n x` triangles and
two Hamilton cycles. Uses Simpson (defect 2) for `x ≥ 1`. -/
theorem bm_lemma_3_5 (hL : SimpsonLangford) (hH : SimpsonHooked) {x : ℕ} (hn : 6 * x + 4 < n) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 1 (3 * x + 2))) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact bm35_zero (by omega)
  have hq : 2 * 2 * x ≤ x * (x + 1) + 2 := by
    rcases (show x = 1 ∨ x = 2 ∨ 3 ≤ x by omega) with rfl | rfl | h
    · norm_num
    · norm_num
    · exact hq_of (by omega)
  rcases lang_or_hooked hL hH (x := x) (d := 2) (by norm_num) (fun h => by omega) hq with
    ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 1) (t := 3 * x + 2) (dtp_langford (by norm_num) hx hp) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (gcd_eq_one_of (Nat.gcd_one_left _))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 1) (t := 3 * x + 1) (dtp_hooked (by norm_num) hx hp) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (gcd_eq_one_of (Nat.gcd_one_left _))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

/-- **Lemma 3.6.** `n = 6m + 3`, `x ≤ m - 1`: `⟨{3, ..., 3x + 4}⟩_n` into `n x` triangles and two
Hamilton cycles. Table for `x ≤ 4`, Simpson (defect 3) for `x ≥ 5`. -/
theorem bm_lemma_3_6 (hL : SimpsonLangford) (hH : SimpsonHooked) {m x : ℕ} (hn : n = 6 * m + 3)
    (hxm : x + 1 ≤ m) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 3 (3 * x + 4))) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  by_cases hx4 : x ≤ 4
  · exact bm36_table hn hx4 hxm
  rcases lang_or_hooked hL hH (x := x) (d := 3) (by norm_num) (fun h => by omega)
    (hq_of (by omega)) with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 3 * x + 3) (t := 3 * x + 4) (dtp_langford (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [show 3 * x + 4 = 3 * x + 3 + 1 by ring]; exact BM31.gcd_succ _))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 3 * x + 2) (t := 3 * x + 4) (dtp_hooked (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_two_odd (by ring) (by omega))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

/-- **Lemma 3.7.** `n ≡ 0, 3 (mod 6)`, `m = ⌊n/6⌋`, `x ≤ m - 2`: `⟨{3, 5, 6, ..., 3x + 5}⟩_n`
into `n x` triangles and two Hamilton cycles. Table for `x ≤ 8`, Simpson (defect 5) for `x ≥ 9`. -/
theorem bm_lemma_3_7 (hL : SimpsonLangford) (hH : SimpsonHooked) {x : ℕ} (hn3 : n % 3 = 0)
    (hxm : x + 2 ≤ n / 6) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (insert 3 (Finset.Icc 5 (3 * x + 5)))) (ts ++ [H1, H2]) ∧
      ts.length = n * x ∧ (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  by_cases hx8 : x ≤ 8
  · exact bm37_table hn3 hx8 hxm
  rcases lang_or_hooked hL hH (x := x) (d := 5) (by norm_num) (fun h => by omega)
    (hq_of (by omega)) with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 3) (t := 3 * x + 5) (dtp_langford (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [Nat.gcd_rec, show (3 * x + 5) % 3 = 2 by omega]; norm_num))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 3) (t := 3 * x + 4) (dtp_hooked (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [Nat.gcd_rec, show (3 * x + 4) % 3 = 1 by omega]; norm_num))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

end BMDT
end Alspach
