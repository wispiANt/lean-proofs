module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

def prefixSize (size : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ range i, size k

theorem prefixSize_succ (size : ℕ → ℕ) (i : ℕ) :
    prefixSize size (i + 1) = prefixSize size i + size i := by
  simp [prefixSize, sum_range_succ]

private theorem prefixSize_mono (size : ℕ → ℕ) : Monotone (prefixSize size) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun _ _ _ => Nat.zero_le _

/-- The consecutive intervals of the prescribed lengths tile the prefix. -/
theorem mem_prefix_intervals (size : ℕ → ℕ) (q x : ℕ) :
    x < prefixSize size q ↔
      ∃ i < q, x ∈ Ico (prefixSize size i) (prefixSize size (i + 1)) := by
  constructor
  · induction q with
    | zero => simp [prefixSize]
    | succ q ih =>
      intro hx
      by_cases hl : x < prefixSize size q
      · obtain ⟨i, hi, hm⟩ := ih hl
        exact ⟨i, by omega, hm⟩
      · exact ⟨q, Nat.lt_succ_self _, mem_Ico.mpr ⟨by omega, hx⟩⟩
  · rintro ⟨i, hi, hm⟩
    exact (mem_Ico.mp hm).2.trans_le (prefixSize_mono size (by omega))

/-- A circular arc starts at a position in the unwrapped order. -/
def arc (n start len : ℕ) : Finset ℕ :=
  (range len).image (fun k => (start + k) % n)

theorem arc_card {n start len : ℕ} (hlen : len ≤ n) :
    (arc n start len).card = len := by
  unfold arc
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  exact (Nat.ModEq.add_left_cancel' start hij).eq_of_lt_of_lt
    ((mem_range.mp hi).trans_le hlen) ((mem_range.mp hj).trans_le hlen)

theorem arc_cover {n q : ℕ} (size : ℕ → ℕ) (h : n ≤ prefixSize size q) :
    ∀ x < n, ∃ i < q, x ∈ arc n (prefixSize size i) (size i) := by
  intro x hx
  obtain ⟨i, hi, hm⟩ := (mem_prefix_intervals size q x).mp (hx.trans_le h)
  have ⟨ha, hb⟩ := mem_Ico.mp hm
  rw [prefixSize_succ] at hb
  refine ⟨i, hi, mem_image.mpr ⟨x - prefixSize size i, mem_range.mpr (by omega), ?_⟩⟩
  rw [show prefixSize size i + (x - prefixSize size i) = x by omega,
    Nat.mod_eq_of_lt hx]

/-- Extra row uses the first E inside labels and first F outside labels.
Partner intervals are consecutive inside. Outside, they wrap only within
the labels left over from the extra row. -/
def extraLabels (m E F : ℕ) : Finset ℕ :=
  range E ∪ Ico m (m + F)

def partnerLabels (m N E F : ℕ) (inside outside : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  Ico (E + prefixSize inside i) (E + prefixSize inside (i + 1)) ∪
    (arc (N - F) (prefixSize outside i) (outside i)).image (fun x => m + F + x)

theorem extra_partner_disjoint {m N E F q : ℕ} (inside outside : ℕ → ℕ)
    (hm : E + prefixSize inside q ≤ m) :
    ∀ i < q, Disjoint (extraLabels m E F) (partnerLabels m N E F inside outside i) := by
  intro i hi
  have hstop := prefixSize_mono inside (show i + 1 ≤ q by omega)
  apply disjoint_left.mpr
  intro x hx hy
  simp only [extraLabels, partnerLabels, mem_union, mem_range, mem_Ico, mem_image] at hx hy
  rcases hy with ⟨hl, hu⟩ | ⟨y, _, rfl⟩
  · rcases hx with hx | ⟨hx, _⟩ <;> omega
  · rcases hx with hx | ⟨_, hx⟩ <;> omega

theorem extra_partner_cover {m N E F q : ℕ} (inside outside : ℕ → ℕ)
    (hn : N ≤ F + prefixSize outside q) :
    ∀ x : ℕ, x < E + prefixSize inside q ∨ (m ≤ x ∧ x < m + N) →
      x ∈ extraLabels m E F ∨ ∃ i < q, x ∈ partnerLabels m N E F inside outside i := by
  intro x hx
  rcases hx with hpre | ⟨hmin, hmax⟩
  · by_cases hE : x < E
    · exact Or.inl (mem_union_left _ (mem_range.mpr hE))
    · obtain ⟨i, hi, hmem⟩ := (mem_prefix_intervals inside q (x - E)).mp (by omega)
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmem
      exact Or.inr ⟨i, hi, mem_union_left _ (mem_Ico.mpr ⟨by omega, by omega⟩)⟩
  · by_cases hF' : x < m + F
    · exact Or.inl (mem_union_right _ (mem_Ico.mpr ⟨hmin, hF'⟩))
    · obtain ⟨i, hi, hmem⟩ := arc_cover outside (show N - F ≤ prefixSize outside q by omega)
        (x - (m + F)) (by omega)
      exact Or.inr ⟨i, hi, mem_union_right _ (mem_image.mpr ⟨_, hmem, by omega⟩)⟩

theorem extra_labels_cards {m E F : ℕ} (hE : E ≤ m) :
    ((extraLabels m E F).filter (· < m)).card = E ∧
      ((extraLabels m E F).filter (m ≤ ·)).card = F := by
  have hI : (extraLabels m E F).filter (· < m) = range E := by
    ext x
    simp only [extraLabels, mem_filter, mem_union, mem_range, mem_Ico]
    omega
  have hO : (extraLabels m E F).filter (m ≤ ·) = Ico m (m + F) := by
    ext x
    simp only [extraLabels, mem_filter, mem_union, mem_range, mem_Ico]
    omega
  simp [hI, hO]

theorem partner_labels_cards {m N E F q : ℕ} (inside outside : ℕ → ℕ)
    (hm : E + prefixSize inside q ≤ m) (i : ℕ) (hi : i < q)
    (hlen : outside i ≤ N - F) :
    ((partnerLabels m N E F inside outside i).filter (· < m)).card = inside i ∧
      ((partnerLabels m N E F inside outside i).filter (m ≤ ·)).card = outside i := by
  let L := Ico (E + prefixSize inside i) (E + prefixSize inside (i + 1))
  let R := (arc (N - F) (prefixSize outside i) (outside i)).image (fun x => m + F + x)
  have hstop := prefixSize_mono inside (show i + 1 ≤ q by omega)
  have hL : ∀ x ∈ L, x < m := by
    intro x hx
    have := (mem_Ico.mp hx).2
    omega
  have hR : ∀ x ∈ R, m ≤ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    omega
  change ((L ∪ R).filter (· < m)).card = inside i ∧
    ((L ∪ R).filter (m ≤ ·)).card = outside i
  have h₁ : (L ∪ R).filter (· < m) = L := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hl | hr, hx⟩
      · exact hl
      · exact (not_lt_of_ge (hR x hr) hx).elim
    · exact fun hx => ⟨Or.inl hx, hL x hx⟩
  have h₂ : (L ∪ R).filter (m ≤ ·) = R := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hl | hr, hx⟩
      · exact (not_lt_of_ge hx (hL x hl)).elim
      · exact hr
    · exact fun hx => ⟨Or.inr hx, hR x hx⟩
  rw [h₁, h₂]
  constructor
  · simp [L, prefixSize_succ, ← Nat.add_assoc]
  · unfold R
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), arc_card hlen]

/-- The deficit of each partner is the quotient or one more, according
to whether its index falls in the remainder of the Euclidean division. -/
def partnerDeficit (q excess i : ℕ) : ℕ :=
  excess / q + if i < excess % q then 1 else 0

theorem partnerDeficit_sum {q excess : ℕ} (hq : 0 < q) :
    prefixSize (partnerDeficit q excess) q = excess := by
  classical
  have hsub : (range q).filter (fun i => i < excess % q) = range (excess % q) := by
    ext i
    simp only [mem_filter, mem_range]
    have hmod := Nat.mod_lt excess hq
    omega
  unfold prefixSize partnerDeficit
  rw [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, ← sum_filter, hsub,
    sum_const, card_range, Nat.nsmul_eq_mul, mul_one, add_comm, Nat.mod_add_div]

example : arc 5 4 3 = {0, 1, 4} := by decide
example : prefixSize (partnerDeficit 4 6) 4 = 6 := by decide

end WindowRanks
