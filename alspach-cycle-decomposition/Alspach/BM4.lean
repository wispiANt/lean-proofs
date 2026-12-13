module

public import Alspach.BM32
public import Alspach.BM33Main
public import Alspach.BM34Main
public import Alspach.BMLang

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Section 4: the general cases of Lemmas 4.3-4.8

`BMDec n a h`: `a` triangles and `h` Hamilton cycles packing `K_n`; for odd `n` they decompose
`K_n`, for even `n` the leave is a perfect matching (`K_n - F`, BM's convention).

Each lemma is "a decomposition of `⟨{1, ..., D}⟩_n` from Section 3, plus Lemma 3.1 on the rest"
(`from_head`, `tail`). Proved here (Simpson's theorem as the named hypotheses of `BMLang`):
* `lemma_4_3` (BM 4.3 and 4.6, `i ≥ 1`, and `i = 0` when `n ≡ 5 (mod 6)`): Lemma 3.5 + 3.1;
* `lemma_4_4` (BM 4.4, `i ≥ 1`): Lemmas 3.2, 3.6, 3.1;
* `lemma_4_5` (BM 4.5 and 4.7, `i ≥ 2`): Lemmas 3.3, 3.7, 3.1;
* `lemma_4_8` (BM 4.8, `i ≥ 2`): Lemmas 3.4, 3.7, 3.1.
Not here: the small cases resting on outside results (STS / `K_n - F` triangle decompositions,
Colbourn-Rosa Theorem 2.2, BM Lemmas 4.1, 4.2) and Theorems 4.1, 4.2.
-/

namespace Alspach
namespace BM4

open Finset BMT BMDT

theorem _root_.Alspach.IsDecomp.perm' {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {cs cs' : List (List V)}
    (h : IsDecomp E cs) (p : cs.Perm cs') : IsDecomp E cs' := by
  have pe : (edgesOf cs).Perm (edgesOf cs') := p.flatMap_right cycleEdges
  exact ⟨⟨fun c hc => h.toIsPacking.isCycle c (p.mem_iff.2 hc),
    pe.nodup_iff.1 h.toIsPacking.nodup, fun e he => h.toIsPacking.subset e (pe.mem_iff.2 he)⟩,
    fun e he => pe.mem_iff.1 (h.cover e he)⟩

variable {n : ℕ} [NeZero n]

/-- `a` triangles and `h` Hamilton cycles: a decomposition of `K_n` (odd `n`), of `K_n - F`
(even `n`, the leave `F` a perfect matching). -/
def BMDec (n : ℕ) [NeZero n] (a h : ℕ) : Prop :=
  ∃ ts hs : List (List (ZMod n)), ts.length = a ∧ (∀ c ∈ ts, c.length = 3) ∧ hs.length = h ∧
    (∀ c ∈ hs, c.length = n) ∧ IsPacking (completeEdges (ZMod n)) (ts ++ hs) ∧
    (n % 2 = 1 → IsDecomp (completeEdges (ZMod n)) (ts ++ hs)) ∧
    (n % 2 = 0 → ∀ v, deg (leave (completeEdges (ZMod n)) (ts ++ hs)) v = 1)

/-- Two heads on disjoint difference sets. -/
theorem head2 {S1 S2 : Finset ℕ} {D : ℕ} (hU : S1 ∪ S2 = Finset.Icc 1 D) (hd : Disjoint S1 S2)
    (hb1 : ∀ s ∈ S1, 1 ≤ s ∧ 2 * s ≤ n) (hb2 : ∀ s ∈ S2, 1 ≤ s ∧ 2 * s ≤ n)
    {ts1 hs1 ts2 hs2 : List (List (ZMod n))} (h1 : IsDecomp (circulant n S1) (ts1 ++ hs1))
    (h2 : IsDecomp (circulant n S2) (ts2 ++ hs2)) :
    IsDecomp (circulant n (Finset.Icc 1 D)) ((ts1 ++ ts2) ++ (hs1 ++ hs2)) := by
  rw [← hU, circulant_union]
  refine (h1.append h2 (disjoint_circulant hd hb1 hb2)).perm' ?_
  have q := (List.perm_append_comm (l₁ := hs1) (l₂ := ts2)).append_right hs2
  have q2 := q.append_left ts1
  simpa only [List.append_assoc] using q2

/-- Lemma 3.1 on the differences above `D`. -/
theorem rest {D : ℕ} (hDn : D ≤ (n - 1) / 2) (hn3 : 3 ≤ n) :
    ∃ hs : List (List (ZMod n)), IsPacking (circulant n (Finset.Icc (D + 1) (n / 2))) hs ∧
      (∀ c ∈ hs, c.length = n) ∧ hs.length = (n - 1) / 2 - D ∧
      (n % 2 = 1 → leave (circulant n (Finset.Icc (D + 1) (n / 2))) hs = ∅) ∧
      (n % 2 = 0 → ∀ v, ∃! w, s(v, w) ∈ leave (circulant n (Finset.Icc (D + 1) (n / 2))) hs) := by
  by_cases h0 : D < (n - 1) / 2
  · obtain ⟨cs, hP, hlen, hl, ho, he⟩ :=
      BM31.bm31_circ (n := n) (h := (n - 1) / 2 - D) (by omega) (by omega)
    have e : (n - 1) / 2 + 1 - ((n - 1) / 2 - D) = D + 1 := by omega
    rw [e] at hP ho he
    exact ⟨cs, hP, hl, hlen, ho, he⟩
  · refine ⟨[], isPacking_nil, by simp, by simp only [List.length_nil]; omega,
      fun h1 => ?_, fun h1 v => ?_⟩
    · rw [BM31.leave_nil, Finset.Icc_eq_empty (by omega), circulant_empty]
    · rw [BM31.leave_nil, show D + 1 = n / 2 by omega, Finset.Icc_self]
      obtain ⟨c, hc⟩ : ∃ c, n = 2 * c + 2 := ⟨n / 2 - 1, by omega⟩
      have := BM31.half_matching (n := n) c hc v
      rwa [show c + 1 = n / 2 by omega] at this

/-- A decomposition of `⟨{1, ..., D}⟩_n` extends to `K_n` (odd) or `K_n - F` (even). -/
theorem tail {D : ℕ} (hn3 : 3 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ (n - 1) / 2)
    {cs : List (List (ZMod n))} (hcs : IsDecomp (circulant n (Finset.Icc 1 D)) cs) :
    ∃ hs : List (List (ZMod n)), hs.length = (n - 1) / 2 - D ∧ (∀ c ∈ hs, c.length = n) ∧
      IsPacking (completeEdges (ZMod n)) (cs ++ hs) ∧
      (n % 2 = 1 → IsDecomp (completeEdges (ZMod n)) (cs ++ hs)) ∧
      (n % 2 = 0 → ∀ v, deg (leave (completeEdges (ZMod n)) (cs ++ hs)) v = 1) := by
  obtain ⟨hs, hP, hl, hlen, ho, he⟩ := rest (n := n) hDn hn3
  have hU : completeEdges (ZMod n) =
      circulant n (Finset.Icc 1 D) ∪ circulant n (Finset.Icc (D + 1) (n / 2)) := by
    rw [completeEdges_eq_circulant, ← circulant_union]
    congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hd : Disjoint (circulant n (Finset.Icc 1 D)) (circulant n (Finset.Icc (D + 1) (n / 2))) :=
    disjoint_circulant
      (by rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)
      (by intro s hs; simp only [Finset.mem_Icc] at hs; omega)
      (by intro s hs; simp only [Finset.mem_Icc] at hs; omega)
  have hPP := hcs.toIsPacking.append hP hd
  have hlv := leave_append hcs.toIsPacking hP hd
  rw [(isDecomp_iff_leave_eq_empty.1 hcs).2, Finset.empty_union] at hlv
  refine ⟨hs, hlen, hl, by rw [hU]; exact hPP, fun h1 => ?_, fun h1 v => ?_⟩
  · rw [hU]; exact isDecomp_iff_leave_eq_empty.2 ⟨hPP, by rw [hlv]; exact ho h1⟩
  · rw [hU, hlv]; exact BM31.deg_eq_one (he h1 v)

theorem from_head {D a h0 : ℕ} (hn3 : 3 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ (n - 1) / 2)
    {ts hs0 : List (List (ZMod n))} (h : IsDecomp (circulant n (Finset.Icc 1 D)) (ts ++ hs0))
    (ha : ts.length = a) (h3 : ∀ c ∈ ts, c.length = 3) (hh : hs0.length = h0)
    (hl : ∀ c ∈ hs0, c.length = n) : BMDec n a (h0 + ((n - 1) / 2 - D)) := by
  obtain ⟨hs, hlen, hsl, hP, ho, he⟩ := tail hn3 hD hDn h
  refine ⟨ts, hs0 ++ hs, ha, h3, by simp [hh, hlen], ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hl c hc
    · exact hsl c hc
  · rw [← List.append_assoc]; exact hP
  · intro h1; rw [← List.append_assoc]; exact ho h1
  · intro h1; rw [← List.append_assoc]; exact he h1

theorem len3_append {ts1 ts2 : List (List (ZMod n))} (h1 : ∀ c ∈ ts1, c.length = 3)
    (h2 : ∀ c ∈ ts2, c.length = 3) : ∀ c ∈ ts1 ++ ts2, c.length = 3 := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

/-- **BM Lemmas 4.3 and 4.6** (`x = m - i`): if `6x + 4 < n`, then `K_n` (odd) / `K_n - F` (even)
has `n x` triangles and `(n-1)/2 - 3x` Hamilton cycles. -/
theorem lemma_4_3 (hL : SimpsonLangford) (hH : SimpsonHooked) {x : ℕ} (hn : 6 * x + 4 < n) :
    BMDec n (n * x) (2 + ((n - 1) / 2 - (3 * x + 2))) := by
  obtain ⟨ts, H1, H2, h, h1, h2, h3, h4⟩ := bm_lemma_3_5 hL hH hn
  refine from_head (by omega) (by omega) (by omega) h h1 h2 (by simp) ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h3
  · exact h4

/-- **BM Lemma 4.4** (`x = m - i`, `i ≥ 1`): `n = 6m + 3`, `x ≤ m - 1`: `K_n` into
`n/3 + n x` triangles and `3 + (n-1)/2 - (3x + 4) = 3(m - x)` Hamilton cycles. -/
theorem lemma_4_4 (hL : SimpsonLangford) (hH : SimpsonHooked) {m x : ℕ} (hn : n = 6 * m + 3)
    (hxm : x + 1 ≤ m) : BMDec n (n / 3 + n * x) (3 + ((n - 1) / 2 - (3 * x + 4))) := by
  obtain ⟨ts1, H, h1, l1, t1, k⟩ := bm_lemma_3_2 (n := n) (by omega) (by omega)
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_6 hL hH hn hxm
  have hh := head2 (S1 := {1, 2}) (S2 := Finset.Icc 3 (3 * x + 4)) (D := 3 * x + 4)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact k
  · exact k1
  · exact k2

/-- **BM Lemmas 4.5 and 4.7** (`x = m - i`, `i ≥ 2`): `n ≡ 0 (mod 3)`, `n ≥ 12`,
`x ≤ ⌊n/6⌋ - 2`: `2n/3 + n x` triangles and `3 + (n-1)/2 - (3x + 5)` Hamilton cycles. -/
theorem lemma_4_5 (hL : SimpsonLangford) (hH : SimpsonHooked) {x : ℕ} (h3 : n % 3 = 0)
    (h12 : 12 ≤ n) (hxm : x + 2 ≤ n / 6) :
    BMDec n (2 * n / 3 + n * x) (3 + ((n - 1) / 2 - (3 * x + 5))) := by
  obtain ⟨ts1, H, h1, l1, t1, k⟩ := bm_lemma_3_3 (n := n) h3 h12
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_7 hL hH h3 hxm
  have hh := head2 (S1 := {1, 2, 4}) (S2 := insert 3 (Finset.Icc 5 (3 * x + 5)))
    (D := 3 * x + 5)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact k
  · exact k1
  · exact k2

/-- **BM Lemma 4.8** (`x = m - i`, `i ≥ 2`): `n ≡ 0 (mod 6)`, `n ≥ 12`, `x ≤ n/6 - 2`:
`K_n - F` into `n/3 + n x` triangles and `4 + (n-1)/2 - (3x + 5)` Hamilton cycles. -/
theorem lemma_4_8 (hL : SimpsonLangford) (hH : SimpsonHooked) {x : ℕ} (h6 : n % 6 = 0)
    (h12 : 12 ≤ n) (hxm : x + 2 ≤ n / 6) :
    BMDec n (n / 3 + n * x) (4 + ((n - 1) / 2 - (3 * x + 5))) := by
  obtain ⟨ts1, H, H', h1, l1, t1, k, k'⟩ := bm_lemma_3_4 (n := n) h6 h12
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_7 hL hH (by omega) hxm
  have hh := head2 (S1 := {1, 2, 4}) (S2 := insert 3 (Finset.Icc 5 (3 * x + 5)))
    (D := 3 * x + 5)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact k
  · exact k'
  · exact k1
  · exact k2

end BM4
end Alspach
