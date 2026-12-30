module

public import Spanning.Path
public import Spanning.Objective

@[expose] public section
namespace Spanning

variable {n : Nat} {T D : Digraph n} {x y : Fin n}

/-- Degree differences along a flexible walk are bounded independently of its length. -/
theorem reachable_bound (m : Minimum T D) (p : Reach (Flex T D) [] x y) :
    indeg T y ≤ indeg T x + 1 := by
  by_cases eq : x = y
  · subst y
    omega
  obtain ⟨U,t,s,tr⟩ := reverse_path m.1 m.2.1 p eq
  exact transfer_bound m t s tr

private theorem degree_sum_bound {k : Nat} (hx : indeg T x < k) (R : List (Fin n))
    (h : ∀ b ∈ R, indeg T b ≤ k) :
    (R.map (indeg T)).sum ≤ k * R.length ∧
    (x ∈ R → (R.map (indeg T)).sum < k * R.length) := by
  induction R with
  | nil => simp
  | cons a R ih =>
    have ha := h a (by simp)
    obtain ⟨le,lt⟩ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro (rfl | mem)
    · omega
    · have := lt mem
      omega

/-- A deficient vertex generates a set closed under flexible arcs. Every
available entry is retained, yet the mean indegree is strictly below k. -/
theorem low_set {k : Nat} (m : Minimum T D) (hx : indeg T x < k) :
    ∃ R : List (Fin n), R.Nodup ∧ (∀ a b, a ∉ R → b ∈ R → D a b → T a b) ∧
      (R.map (indeg T)).sum < k * R.length := by
  classical
  let R := (List.finRange n).filter fun v => decide (Reach (Flex T D) [] x v)
  have mem (b : Fin n) : b ∈ R ↔ Reach (Flex T D) [] x b := by
    simp [R,List.mem_finRange]
  refine ⟨R, (List.nodup_finRange n).filter _, ?_, ?_⟩
  · intro a b ha hb e
    have ne : a ≠ b := by intro eq; exact ha (eq.symm ▸ hb)
    rcases m.1.1.2 a b ne with arc | rev
    · exact arc
    · exact False.elim (ha ((mem a).mpr (.step ((mem b).mp hb) ⟨rev,e⟩ (by simp))))
  · have bound (b) (hb : b ∈ R) : indeg T b ≤ k :=
      Nat.le_trans (reachable_bound m ((mem b).mp hb)) hx
    exact (degree_sum_bound hx R bound).2 ((mem x).mpr (.refl (by simp)))

end Spanning
