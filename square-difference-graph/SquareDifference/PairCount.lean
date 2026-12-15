module

public import Mathlib
public import SquareDifference.FiniteSarkozy

@[expose] public section

/-!
# Square-difference pairs in dense sets

`Alweiss.square_pair_count`: for each `D ≥ 1` there is `m ≥ 2` such that every `A ⊆ range N` with
`N ≤ D |A|` has at least `N Q / (4 D m²)` ordered pairs `(a, a + d²)`, `d > 0`, whenever
`4 D m Q² ≤ N`. This is the dense-set edge count in Nguyen's argument for fixed `D`.

Route. `m` comes from `Alweiss.finite_sarkozy` at density `1/(2D)`.
For `1 ≤ q ≤ Q` and `x < N` the trace is `{i < m : x + i q² ∈ A}`. Shifting by `i q²` loses at most
`i q²` points of `A`, so the incidence total `I` satisfies `3 N m ≤ 4 D I`; bad starts carry trace
`< m/(2D)`, so `2 D I ≤ N m + 2 D m G`, whence `N ≤ 4 D G`. A good start has `i < j` in its trace
with `j - i` a positive square `d²`; then `(x + i q², x + j q²)` is a square pair with root `d q`.
Recording the endpoints and `(i, j)` determines `q` and then `x`. No wraparound.
-/

namespace Alweiss

open Finset

/-- Ordered pairs `(a, b)` of `A` with `b = a + d²`, `d > 0`. -/
noncomputable def squarePairs (A : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (A ×ˢ A).filter (fun p => ∃ d : ℕ, 0 < d ∧ p.2 = p.1 + d * d)

theorem mem_squarePairs {A : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ squarePairs A ↔ a ∈ A ∧ b ∈ A ∧ ∃ d : ℕ, 0 < d ∧ b = a + d * d := by
  simp only [squarePairs, mem_filter, mem_product]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **Trace lemma.** A witness length at density `1/(2D)` from `finite_sarkozy`. -/
theorem trace_witness (D : ℕ) (hD : 1 ≤ D) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ T : Finset ℕ, T ⊆ range m → m ≤ 2 * D * T.card →
      ∃ i j d : ℕ, i ∈ T ∧ j ∈ T ∧ 0 < d ∧ j = i + d * d := by
  have hDpos : (0 : ℝ) < 2 * (D : ℝ) := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  obtain ⟨M, hM⟩ := finite_sarkozy (1 / (2 * (D : ℝ))) (one_div_pos.mpr hDpos)
  obtain ⟨m, hMm, hm2⟩ : ∃ m : ℕ, M ≤ m ∧ 2 ≤ m := ⟨max M 2, le_max_left _ _, le_max_right _ _⟩
  refine ⟨m, hm2, fun T hT hcard => ?_⟩
  apply hM m hMm T hT
  have h : (m : ℝ) ≤ 2 * (D : ℝ) * (T.card : ℝ) := by exact_mod_cast hcard
  rw [one_div, inv_mul_le_iff₀ hDpos]
  exact h

/-- Indices `i < m` with `x + i q² ∈ A`. -/
def idxTrace (A : Finset ℕ) (m q x : ℕ) : Finset ℕ :=
  (range m).filter (fun i => x + i * (q * q) ∈ A)

/-- Shifting by `t` loses at most `t` points of `A ⊆ range N`. -/
theorem card_le_shift {A : Finset ℕ} {N : ℕ} (hA : A ⊆ range N) (t : ℕ) :
    A.card ≤ ((range N).filter (fun x => x + t ∈ A)).card + t := by
  have h1 : (A.filter (fun a => a < t)).card ≤ t := by
    calc (A.filter (fun a => a < t)).card ≤ (range t).card :=
          card_le_card (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
      _ = t := card_range t
  have h2 : (A.filter (fun a => ¬ a < t)).card ≤ ((range N).filter (fun x => x + t ∈ A)).card := by
    apply card_le_card_of_injOn (fun a => a - t)
    · intro a ha
      simp only [mem_coe, mem_filter, mem_range] at ha ⊢
      have haN := mem_range.mp (hA ha.1)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact ha.1
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter] at ha hb
      simp only at hab
      omega
  have h3 : A.card ≤ (A.filter (fun a => a < t)).card + (A.filter (fun a => ¬ a < t)).card := by
    calc A.card ≤ (A.filter (fun a => a < t) ∪ A.filter (fun a => ¬ a < t)).card := by
          apply card_le_card
          intro a ha
          by_cases h : a < t <;> simp [ha, h] <;> omega
      _ ≤ _ := card_union_le _ _
  omega

/-- **Fixed-`q` incidence bound.** At least `N/(4D)` starts `x < N` have dense trace. -/
theorem fixed_q {A : Finset ℕ} {N D m q : ℕ} (hm : 0 < m) (hA : A ⊆ range N)
    (hdense : N ≤ D * A.card) (hq : 4 * D * m * (q * q) ≤ N) :
    N ≤ 4 * D * ((range N).filter (fun x => m ≤ 2 * D * (idxTrace A m q x).card)).card := by
  obtain ⟨G, hG⟩ : ∃ G, G = ((range N).filter (fun x => m ≤ 2 * D * (idxTrace A m q x).card)).card :=
    ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ x ∈ range N, (idxTrace A m q x).card := ⟨_, rfl⟩
  rw [← hG]
  have hswap : I = ∑ i ∈ range m, ((range N).filter (fun x => x + i * (q * q) ∈ A)).card := by
    simp only [hI, idxTrace, card_filter]
    exact sum_comm
  have hper : ∀ i ∈ range m,
      3 * N ≤ 4 * D * ((range N).filter (fun x => x + i * (q * q) ∈ A)).card := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := card_le_shift hA (i * (q * q))
    have h2 : 4 * D * (i * (q * q)) ≤ N :=
      calc 4 * D * (i * (q * q)) ≤ 4 * D * (m * (q * q)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi'.le)
        _ = 4 * D * m * (q * q) := by ring
        _ ≤ N := hq
    have h3 := Nat.mul_le_mul_left (4 * D) h1
    rw [mul_add] at h3
    nlinarith [h3, h2, hdense]
  have hlow : 3 * N * m ≤ 4 * D * I :=
    calc 3 * N * m = ∑ i ∈ range m, 3 * N := by rw [sum_const, card_range, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ range m, 4 * D * ((range N).filter (fun x => x + i * (q * q) ∈ A)).card :=
          sum_le_sum hper
      _ = 4 * D * I := by rw [hswap, mul_sum]
  have hx : ∀ x ∈ range N, 2 * D * (idxTrace A m q x).card ≤
      m + if m ≤ 2 * D * (idxTrace A m q x).card then 2 * D * m else 0 := by
    intro x _
    have hT : (idxTrace A m q x).card ≤ m :=
      (card_filter_le _ _).trans (card_range m).le
    by_cases h : m ≤ 2 * D * (idxTrace A m q x).card
    · simp only [h, ↓reduceIte]
      have := Nat.mul_le_mul_left (2 * D) hT
      omega
    · simp only [h, ↓reduceIte]
      omega
  have hup : 2 * D * I ≤ N * m + G * (2 * D * m) :=
    calc 2 * D * I = ∑ x ∈ range N, 2 * D * (idxTrace A m q x).card := by rw [hI, mul_sum]
      _ ≤ ∑ x ∈ range N, (m + if m ≤ 2 * D * (idxTrace A m q x).card then 2 * D * m else 0) :=
          sum_le_sum hx
      _ = N * m + G * (2 * D * m) := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter, sum_const,
            smul_eq_mul, ← hG]
  have hfin : N * m ≤ 4 * D * G * m := by nlinarith [hlow, hup]
  exact Nat.le_of_mul_le_mul_right hfin hm

/-- **Square-pair count.** For fixed `D`, a dense `A ⊆ range N` has `≫ N Q` square pairs
when `4 D m Q² ≤ N`. -/
theorem square_pair_count :
    ∀ D : ℕ, D ≥ 1 → ∃ m : ℕ, m ≥ 2 ∧ ∀ N Q : ℕ, 4 * D * m * Q ^ 2 ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ D * A.card →
        N * Q ≤ 4 * D * m ^ 2 * (squarePairs A).card := by
  intro D hD
  obtain ⟨m, hm2, hwit⟩ := trace_witness D hD
  refine ⟨m, hm2, ?_⟩
  intro N Q hNQ A hA hdense
  classical
  have hm : 0 < m := by omega
  have hper : ∀ q ∈ Icc 1 Q,
      N ≤ 4 * D * ((range N).filter (fun x => m ≤ 2 * D * (idxTrace A m q x).card)).card := by
    intro q hq
    have hqQ : q ≤ Q := (mem_Icc.mp hq).2
    apply fixed_q hm hA hdense
    calc 4 * D * m * (q * q) ≤ 4 * D * m * (Q * Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqQ hqQ)
      _ = 4 * D * m * Q ^ 2 := by ring
      _ ≤ N := hNQ
  -- good (q, x)
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (ℕ × ℕ), P = (Icc 1 Q ×ˢ range N).filter
      (fun p => m ≤ 2 * D * (idxTrace A m p.1 p.2).card) := ⟨_, rfl⟩
  have hcard : P.card = ∑ q ∈ Icc 1 Q,
      ((range N).filter (fun x => m ≤ 2 * D * (idxTrace A m q x).card)).card := by
    rw [hPdef, card_filter, sum_product]
    exact sum_congr rfl (fun q _ => (card_filter _ _).symm)
  have hP : N * Q ≤ 4 * D * P.card :=
    calc N * Q = ∑ q ∈ Icc 1 Q, N := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, mul_comm]
      _ ≤ ∑ q ∈ Icc 1 Q,
          4 * D * ((range N).filter (fun x => m ≤ 2 * D * (idxTrace A m q x).card)).card :=
          sum_le_sum hper
      _ = 4 * D * P.card := by rw [hcard, mul_sum]
  -- (q, x, i, j) with both endpoints in A and j - i a positive square
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ × ℕ × ℕ),
      S = (Icc 1 Q ×ˢ range N ×ˢ range m ×ˢ range m).filter
        (fun t => t.2.1 + t.2.2.1 * (t.1 * t.1) ∈ A ∧ t.2.1 + t.2.2.2 * (t.1 * t.1) ∈ A ∧
          ∃ d : ℕ, 0 < d ∧ t.2.2.2 = t.2.2.1 + d * d) := ⟨_, rfl⟩
  have hPS : P.card ≤ S.card :=
    calc P.card ≤ (S.image (fun t => (t.1, t.2.1))).card := by
          apply card_le_card
          intro p hp
          rw [hPdef, mem_filter, mem_product] at hp
          obtain ⟨⟨hq, hx⟩, hgood⟩ := hp
          obtain ⟨i, j, d, hi, hj, hd, hij⟩ :=
            hwit (idxTrace A m p.1 p.2) (filter_subset _ _) hgood
          simp only [idxTrace, mem_filter, mem_range] at hi hj
          rw [mem_image]
          refine ⟨(p.1, p.2, i, j), ?_, rfl⟩
          rw [hS, mem_filter]
          simp only [mem_product, mem_range]
          exact ⟨⟨hq, mem_range.mp hx, hi.1, hj.1⟩, hi.2, hj.2, d, hd, hij⟩
      _ ≤ S.card := card_image_le
  have hS2 : S.card ≤ (squarePairs A ×ˢ (range m ×ˢ range m)).card := by
    apply card_le_card_of_injOn
      (fun t => ((t.2.1 + t.2.2.1 * (t.1 * t.1), t.2.1 + t.2.2.2 * (t.1 * t.1)), (t.2.2.1, t.2.2.2)))
    · rintro ⟨q, x, i, j⟩ ht
      simp only [mem_coe, hS, mem_filter, mem_product, mem_range] at ht ⊢
      obtain ⟨⟨hq, -, hi, hj⟩, ha, hb, d, hd, hij⟩ := ht
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      refine ⟨mem_squarePairs.mpr ⟨ha, hb, d * q, Nat.mul_pos hd (by omega), ?_⟩, hi, hj⟩
      rw [hij]
      ring
    · rintro ⟨q, x, i, j⟩ ht ⟨q', x', i', j'⟩ ht' heq
      simp only [mem_coe, hS, mem_filter, mem_product, mem_range] at ht ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
      subst h3 h4
      obtain ⟨⟨-, -, -, -⟩, -, -, d, hd, hij⟩ := ht
      subst hij
      have hk : d * d * (q * q) = d * d * (q' * q') := by nlinarith [h1, h2]
      have hqq : q * q = q' * q' := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd) hk
      have hqe : q = q' := Nat.mul_self_inj.mp hqq
      subst hqe
      have hxe : x = x' := by omega
      subst hxe
      rfl
  have hS3 : (squarePairs A ×ˢ (range m ×ˢ range m)).card = (squarePairs A).card * (m * m) := by
    rw [card_product, card_product, card_range]
  calc N * Q ≤ 4 * D * P.card := hP
    _ ≤ 4 * D * ((squarePairs A).card * (m * m)) :=
        Nat.mul_le_mul_left _ (hPS.trans (hS2.trans hS3.le))
    _ = 4 * D * m ^ 2 * (squarePairs A).card := by ring

end Alweiss
