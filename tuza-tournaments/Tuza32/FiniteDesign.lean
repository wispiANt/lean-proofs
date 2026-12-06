module

public import Tuza32.FiniteCore

@[expose] public section

open Finset

namespace Tuza32.Finite

variable {n : ℕ}

abbrev Block (n : ℕ) := Fin n × Fin n × Fin n

def edgeKey (u v : Fin n) : ℕ := n * min u.val v.val + max u.val v.val

def blockEdges (t : Block n) : List ℕ :=
  [edgeKey t.1 t.2.1, edgeKey t.1 t.2.2, edgeKey t.2.1 t.2.2]

def scanEdges : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, seen => !(seen.testBit k) && scanEdges ks (seen ||| 2^k)

def edgeCheck (bs : List (Block n)) : Bool :=
  scanEdges (bs.flatMap blockEdges) 0

private lemma scanEdges_sound {l : List ℕ} {seen : ℕ} (h : scanEdges l seen = true) :
    l.Nodup ∧ ∀ k ∈ l, seen.testBit k = false := by
  induction l generalizing seen with
  | nil => simp
  | cons a l ih =>
    have hs : seen.testBit a = false ∧ scanEdges l (seen ||| 2^a) = true := by
      simpa [scanEdges] using h
    obtain ⟨hn, hf⟩ := ih hs.2
    have hnot : a ∉ l := by
      intro ha
      have hk := hf a ha
      simp [Nat.testBit_or, Nat.testBit_two_pow] at hk
    refine ⟨List.nodup_cons.2 ⟨hnot, hn⟩, ?_⟩
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hs.1
    · have hp := hf k hk
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hp
      exact hp.1

private lemma mem_blockEdges {t : Block n} {u v : Fin n} (hu : u ∈ verts t)
    (hv : v ∈ verts t) (hne : u ≠ v) : edgeKey u v ∈ blockEdges t := by
  rcases t with ⟨a,b,c⟩
  simp only [verts, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp_all [edgeKey, blockEdges, min_comm, max_comm]

/-- Scan the encoded undirected edges with a bit mask. Any two blocks
sharing two points would have contributed the same key twice. -/
theorem edgeCheck_sound {bs : List (Block n)} (h : edgeCheck bs = true) :
    (bs.map verts).Pairwise fun B C => (B ∩ C).card ≤ 1 := by
  have hn : (bs.flatMap blockEdges).Nodup := (scanEdges_sound h).1
  rw [List.pairwise_map]
  refine ((List.nodup_flatMap.1 hn).2).imp fun {t u} hdis => ?_
  by_contra! h
  obtain ⟨a, ha, b, hb, hn⟩ := one_lt_card.1 h
  exact List.disjoint_left.1 hdis (mem_blockEdges (mem_inter.1 ha).1 (mem_inter.1 hb).1 hn)
    (mem_blockEdges (mem_inter.1 ha).2 (mem_inter.1 hb).2 hn)

end Tuza32.Finite
