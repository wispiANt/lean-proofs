module

public import Alspach.BMTools

@[expose] public section

/-!
# BM32: Bryant-Maenhaut 2004, Lemma 3.2

For `n ≡ 0 (mod 3)`, `n ≥ 6`, `⟨{1, 2}⟩_n` decomposes into `n/3` triangles and one Hamilton cycle.
Triangles `(3j, 3j+1, 3j+2)`; the Hamilton cycle is `(D_0, ..., D_{n/3-1})` with
`D_i = 3i+1, 3i+3, 3i+2` (the paper's), here `BM31.hl n (f k)`.
-/

namespace Alspach
namespace BM32

open Finset BMT

/-- Position `i` of the Hamilton cycle `(D_0, D_1, ...)`, `n = 3k`. -/
def f (k i : ℕ) : ℕ :=
  if i % 3 = 0 then 3 * (i / 3) + 1
  else if i % 3 = 1 then (if i / 3 + 1 = k then 0 else 3 * (i / 3) + 3)
  else 3 * (i / 3) + 2

/-- The triangles `(3j, 3j+1, 3j+2)`. -/
def T (k : ℕ) : List (ℕ × ℕ × ℕ) := (List.range k).map (fun j => (3 * j, 3 * j + 1, 3 * j + 2))

theorem mem_T {k j : ℕ} (hj : j < k) : (3 * j, 3 * j + 1, 3 * j + 2) ∈ T k :=
  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

variable {n : ℕ} [NeZero n]

theorem edge12 {x y : ℕ} (hn : 6 ≤ n) (hx : x < n) (hy : y < n)
    (h : x = y + 1 ∨ y = x + 1 ∨ x + n = y + 1 ∨ y + n = x + 1 ∨
      x = y + 2 ∨ y = x + 2 ∨ x + n = y + 2 ∨ y + n = x + 2) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n {1, 2} := by
  rcases h with h | h | h | h | h | h | h | h
  · exact edge_d (s := 1) (by simp) le_rfl (by omega) hx hy (by omega)
  · exact edge_d (s := 1) (by simp) le_rfl (by omega) hx hy (by omega)
  · exact edge_d (s := 1) (by simp) le_rfl (by omega) hx hy (by omega)
  · exact edge_d (s := 1) (by simp) le_rfl (by omega) hx hy (by omega)
  · exact edge_d (s := 2) (by simp) (by omega) (by omega) hx hy (by omega)
  · exact edge_d (s := 2) (by simp) (by omega) (by omega) hx hy (by omega)
  · exact edge_d (s := 2) (by simp) (by omega) (by omega) hx hy (by omega)
  · exact edge_d (s := 2) (by simp) (by omega) (by omega) hx hy (by omega)

theorem lemma_3_2_k (k : ℕ) (hk : 2 ≤ k) (hn : n = 3 * k) :
    ∃ ts : List (List (ZMod n)), ∃ H : List (ZMod n),
      IsDecomp (circulant n {1, 2}) (ts ++ [H]) ∧ ts.length = k ∧
      (∀ t ∈ ts, t.length = 3) ∧ H.length = n := by
  subst hn
  have hlt : ∀ i < 3 * k, f k i < 3 * k := by
    intro i hi; unfold f; split_ifs <;> omega
  have hinj : ∀ i < 3 * k, ∀ j < 3 * k, f k i = f k j → i = j := by
    intro i hi j hj h; unfold f at h; split_ifs at h <;> omega
  have hH := BM31.hl_cycle (n := 3 * k) (by omega) hlt hinj
  refine ⟨tris (3 * k) (T k), BM31.hl (3 * k) (f k), ?_, by simp [tris_length, T],
    tris_len3 _, BM31.hl_length _⟩
  apply decomp_of_cover
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · refine tris_cycle ?_ c hc
      intro t ht
      simp only [T, List.mem_map, List.mem_range] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      try simp only
      omega
    · rw [List.mem_singleton] at hc; rw [hc]; exact hH
  · intro e he
    rw [edgesOf_append, List.mem_append] at he
    rcases he with he | he
    · refine tris_sub ?_ e he
      intro t ht
      simp only [T, List.mem_map, List.mem_range] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      exact ⟨edge12 (x := 3 * j) (y := 3 * j + 1) (by omega) (by omega) (by omega) (by omega),
        edge12 (x := 3 * j + 1) (y := 3 * j + 2) (by omega) (by omega) (by omega) (by omega),
        edge12 (x := 3 * j + 2) (y := 3 * j) (by omega) (by omega) (by omega) (by omega)⟩
    · rw [BM31.edgesOf_single] at he
      refine BM31.hl_sub ?_ e he
      intro i hi
      apply edge12 (by omega) (hlt _ hi) (hlt _ (Nat.mod_lt _ (by omega)))
      rw [succ_mod_eq hi]
      unfold f
      split_ifs <;> omega
  · intro e he
    obtain ⟨a, b, s, ha, hb, hs, rfl, hab⟩ := circ_edge he (by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hs with rfl | rfl <;> rcases hr with hr | hr | hr
    · -- difference 1, a = 3j: triangle edge (3j, 3j+1)
      obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j := ⟨a / 3, by omega⟩
      obtain rfl : b = 3 * j + 1 := by omega
      exact mem_first (tris_mem (mem_T (k := k) (j := j) (by omega))).1
    · obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j + 1 := ⟨a / 3, by omega⟩
      obtain rfl : b = 3 * j + 2 := by omega
      exact mem_first (tris_mem (mem_T (k := k) (j := j) (by omega))).2.1
    · -- difference 1, a = 3q+2: Hamilton edge (f (3q+1), f (3q+2)) = (b, a)
      obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
      rw [Sym2.eq_swap]
      refine mem_last (hl_mem (i := 3 * q + 1) (by omega) ?_ ?_)
      · unfold f; split_ifs <;> omega
      · rw [succ_mod_eq (by omega)]; unfold f; split_ifs <;> omega
    · -- difference 2, a = 3j: triangle edge (3j+2, 3j)
      obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j := ⟨a / 3, by omega⟩
      obtain rfl : b = 3 * j + 2 := by omega
      rw [Sym2.eq_swap]
      exact mem_first (tris_mem (mem_T (k := k) (j := j) (by omega))).2.2
    · -- difference 2, a = 3q+1: Hamilton edge (f (3q), f (3q+1)) = (a, b)
      obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 1 := ⟨a / 3, by omega⟩
      refine mem_last (hl_mem (i := 3 * q) (by omega) ?_ ?_)
      · unfold f; split_ifs <;> omega
      · rw [succ_mod_eq (by omega)]; unfold f; split_ifs <;> omega
    · -- difference 2, a = 3q+2: Hamilton edge (f (3q+2), f (3q+3)) = (a, b)
      obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
      refine mem_last (hl_mem (i := 3 * q + 2) (by omega) ?_ ?_)
      · unfold f; split_ifs <;> omega
      · rw [succ_mod_eq (by omega)]; unfold f; split_ifs <;> omega
  · rw [List.map_append, List.sum_append, tris_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BM31.hl_length]
    rw [card_circulant (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)]
    simp [T]
    try omega

end BM32

/-- **Bryant-Maenhaut 2004, Lemma 3.2.** For `n ≡ 0 (mod 3)`, `n ≥ 6`, the circulant `⟨{1, 2}⟩_n`
decomposes into `n/3` triangles and one Hamilton cycle. -/
theorem bm_lemma_3_2 {n : ℕ} [NeZero n] (h3 : n % 3 = 0) (h6 : 6 ≤ n) :
    ∃ ts : List (List (ZMod n)), ∃ H : List (ZMod n),
      IsDecomp (circulant n {1, 2}) (ts ++ [H]) ∧ ts.length = n / 3 ∧
      (∀ t ∈ ts, t.length = 3) ∧ H.length = n := by
  obtain ⟨ts, H, h1, h2, h3', h4⟩ := BM32.lemma_3_2_k (n := n) (n / 3) (by omega) (by omega)
  exact ⟨ts, H, h1, h2, h3', h4⟩

end Alspach
