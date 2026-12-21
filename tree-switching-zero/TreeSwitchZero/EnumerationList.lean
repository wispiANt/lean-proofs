module

public import TreeSwitchZero.EnumerationCenter

@[expose] public section


/-! Exhaustive enumeration by attaching a largest branch and recursing
on the residual rooted tree with a decreasing bound on branch order.
Balanced edges need only one orientation. -/
namespace TreeSwitchZero.Enumeration
open Finset SimpleGraph Shape

def generate : ℕ → ℕ → ℕ → List Shape
  | 0, _, _ => []
  | d + 1, n, k =>
    if n = 1 then [tip] else
    (List.range (min (n - 1) k)).flatMap fun i =>
      let m := i + 1
      (generate d m m).flatMap fun a =>
        ((generate d (n - m) m).filter fun b => decide (first b ≤ key a)).map (fork a)

def largest (t : Shape) := (ofLex (first t)).1

theorem largest_le (t : Shape) : largest t < order t := by
  cases t with
  | tip => exact Nat.zero_lt_one
  | fork a b =>
    change order a < order a + order b
    exact Nat.lt_add_of_pos_right (positive b)

theorem mem_generate {t : Shape} (h : Sorted t) {d k : ℕ}
    (hd : order t ≤ d) (hk : largest t ≤ k) : t ∈ generate d (order t) k := by
  induction t generalizing d k with
  | tip =>
    cases d with
    | zero => exact (Nat.not_lt_of_le hd (positive _)).elim
    | succ d => simp [generate,order]
  | fork a b ia ib =>
    cases d with
    | zero => exact (Nat.not_lt_of_le hd (positive _)).elim
    | succ d =>
      obtain ⟨sa,sb,le⟩ := h
      have la : 0 < order a := positive a
      have lb : 0 < order b := positive b
      change order a ≤ k at hk
      rw [order] at hd
      rw [generate,order,ite_eq_right (by omega)]
      refine List.mem_flatMap.mpr ⟨order a - 1,List.mem_range.mpr (by omega),?_⟩
      dsimp only
      rw [Nat.sub_add_cancel la, Nat.add_sub_cancel_left]
      refine List.mem_flatMap.mpr ⟨a,ia sa (by omega) (largest_le _).le,?_⟩
      have hle : largest b ≤ order a := (Prod.Lex.toLex_le_toLex'.mp le).1
      exact List.mem_map.mpr ⟨b,List.mem_filter.mpr
        ⟨ib sb (by omega) hle,decide_eq_true le⟩,rfl⟩

def oriented : Shape → Bool
  | tip => true
  | fork a b => decide (order a ≠ order b ∨ tag a ≤ tag b)

def shapes (n : ℕ) : List Shape :=
  (generate n n (n / 2)).filter oriented

theorem at_center {t : Shape} (h : Sorted t) (hk : 2 * largest t ≤ order t)
    (ho : oriented t = true) : t ∈ shapes (order t) :=
  List.mem_filter.mpr ⟨mem_generate h le_rfl (by omega),ho⟩

theorem generated {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (ht : G.IsTree) : ∃ t ∈ shapes (Fintype.card V), ∃ r, Realizes G t r univ := by
  obtain ⟨t,r,p,s,h⟩ := centroid ht
  change 2 * largest t ≤ order t at h
  rw [← card_univ,p.card]
  by_cases ho : oriented t = true
  · exact ⟨t,at_center s h ho,r,p⟩
  cases t with
  | tip => exact (ho rfl).elim
  | fork a b =>
    simp [oriented] at ho
    obtain ⟨u,p'⟩ := p.flip
    have le : first a ≤ key b := Prod.Lex.toLex_le_toLex.mpr
      (Or.inl (show largest a < order b from ho.1 ▸ largest_le a))
    have s' : Sorted (fork b a) := ⟨s.2.1,s.1,le⟩
    rw [← p.card, p'.card]
    refine ⟨fork b a,at_center s' ?_ ?_,u,p'⟩
    · change 2 * order b ≤ order b + order a
      omega
    · simp [oriented,ho.2.le]

end TreeSwitchZero.Enumeration

namespace TreeSwitchZero.Enumeration
set_option maxHeartbeats 1000000 in
theorem initial_counts :
    ((List.range 10).map fun n => (shapes (n+1)).length) =
      [1,1,1,2,3,6,11,23,47,106] := by decide +kernel
end TreeSwitchZero.Enumeration
