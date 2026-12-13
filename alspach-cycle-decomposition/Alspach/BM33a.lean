module

public import Alspach.BMFrame

@[expose] public section

/-!
# BM33: Bryant-Maenhaut 2004, Lemma 3.3, cases `n ≡ 3, 6, 12, 15 (mod 18)`

`⟨{1, 2, 4}⟩_n` into `2n/3` triangles and one Hamilton cycle. Triangles
`S1 = (3j, 3j+1, 3j+2)` and `S2 = (3j+2, 3j+4, 3j+6)`; the Hamilton cycle is the paper's
concatenation of the blocks `A_i = 9i, 9i+4, 9i+8`, `B_i = 9i+6, ...`, `C_i = 9i+3, ...`
(`vb n1 n2 o2 o3`: `n1` entries of `A`, then `n2` entries starting at `o2`, then the rest
starting at `o3`). Vertices are written below `2n` and cast into `ZMod n`.
-/

namespace Alspach
namespace BM33

open Finset BMT BMF

/-- `x - y ≡ ±s (mod n)`, for naturals below `2n`. -/
def dd (n x y s : ℕ) : Prop :=
  x = y + s ∨ y = x + s ∨ x + n = y + s ∨ y + n = x + s ∨
    x = y + s + n ∨ y = x + s + n ∨ x + 2 * n = y + s ∨ y + 2 * n = x + s

variable {n : ℕ} [NeZero n]

theorem edge124 {x y : ℕ} (hn : 9 ≤ n) (h : dd n x y 1 ∨ dd n x y 2 ∨ dd n x y 4) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  rcases h with h | h | h
  · exact edge_mod (s := 1) (by simp) le_rfl (by omega) h
  · exact edge_mod (s := 2) (by simp) (by norm_num) (by omega) h
  · exact edge_mod (s := 4) (by simp) (by norm_num) (by omega) h

theorem card124 (hn : 9 ≤ n) : (circulant n {1, 2, 4}).card = 3 * n := by
  rw [card_circulant (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)]
  simp
  ring

/-- The Hamilton cycle: blocks of three, step 4 inside a block, step 9 between blocks. -/
def vb (n1 n2 o2 o3 i : ℕ) : ℕ :=
  if i < n1 then 9 * (i / 3) + 4 * (i % 3)
  else if i < n1 + n2 then o2 + 9 * ((i - n1) / 3) + 4 * ((i - n1) % 3)
  else o3 + 9 * ((i - n1 - n2) / 3) + 4 * ((i - n1 - n2) % 3)

/-- `S1 ∪ S2`. -/
def L18 (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).map (fun j => (3 * j, 3 * j + 1, 3 * j + 2)) ++
    (List.range k).map (fun j => (3 * j + 2, 3 * j + 4, 3 * j + 6))

set_option maxHeartbeats 4000000 in
theorem c18_tok {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ t ∈ L18 k, tok n t := by
  intro t ht
  simp only [L18, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
    (dsimp only [tok, cg]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

set_option maxHeartbeats 4000000 in
theorem c18_pw {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    (L18 k).Pairwise (tdisj n) := by
  rw [L18, List.pairwise_append]
  refine ⟨pw_range ?_, pw_range ?_, ?_⟩
  · intro i j hij hj
    dsimp only [tdisj, nd, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro i j hij hj
    dsimp only [tdisj, nd, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    dsimp only [tdisj, nd, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
theorem c18_tE {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ t ∈ L18 k, s(((t.1 : ℕ) : ZMod n), ((t.2.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((t.2.1 : ℕ) : ZMod n), ((t.2.2 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} ∧
      s(((t.2.2 : ℕ) : ZMod n), ((t.1 : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro t ht
  simp only [L18, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
    refine ⟨edge124 (by omega) ?_, edge124 (by omega) ?_, edge124 (by omega) ?_⟩ <;>
    (dsimp only [dd]; omega)

end BM33
end Alspach
