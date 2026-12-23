module

public import InducedPlanar.Rim
public import InducedPlanar.Templates

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829
namespace PlanarTuran

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

theorem shortWalk (hf : G.IsInducedSubgraphFree (pathGraph k))
    {a b : V} (hr : G.Reachable a b) : ∃ p : G.Walk a b, p.length + 1 ≤ k := by
  obtain ⟨p,h⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p,by rw [h]; exact le_of_not_ge fun h => hf (path_of_distance hr h)⟩

theorem balls [Fintype V] [DecidableRel G.Adj] (S : Finset V)
    (B E : ℕ) (hd : ∀ T : Finset V, ∑ x ∈ T, G.degree x ≤ B*T.card+E)
    (h : ∀ x, ∃ y ∈ S, ∃ p : G.Walk x y, p.length ≤ k) :
    Nat.card V ≤ (B+2)^k * (S.card+E) := by
  classical
  have grow (r : ℕ) : ∃ T : Finset V, T.card+E ≤ (B+2)^r * (S.card+E) ∧
      ∀ x y, y ∈ S → ∀ p : G.Walk x y, p.length ≤ r → x ∈ T := by
    induction r with
    | zero =>
      refine ⟨S,by simp,?_⟩
      intro x y hy p hp
      cases p with
      | nil => exact hy
      | cons => simp at hp
    | succ r ih =>
      obtain ⟨T,ht,hh⟩ := ih
      refine ⟨T ∪ T.biUnion (fun v => G.neighborFinset v),?_,?_⟩
      · have he := (Finset.card_union_le T (T.biUnion (fun v => G.neighborFinset v))).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)
        simp only [card_neighborFinset_eq_degree] at he
        rw [pow_succ', Nat.mul_assoc]
        apply le_trans _ (Nat.mul_le_mul_left _ ht)
        rw [Nat.add_mul,Nat.mul_add B]
        have := hd T
        omega
      intro x y hy p hp
      cases p with
      | nil => exact Finset.mem_union_left _ (hh _ _ hy .nil (by simp))
      | cons e p =>
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨_,hh _ _ hy p (by simpa using hp),by simpa using e.symm⟩)
  obtain ⟨T,ht,hh⟩ := grow k
  have he : T = Finset.univ := Finset.eq_univ_of_forall fun x => by
    obtain ⟨y,hy,p,hp⟩ := h x
    exact hh x y hy p hp
  rw [he,Finset.card_univ,← Nat.card_eq_fintype_card] at ht
  omega

end PlanarTuran
