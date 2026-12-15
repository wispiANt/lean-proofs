module

public import MatchingDiameter.Type

@[expose] public section
open Equiv Equiv.Perm SimpleGraph
namespace MatchingDiameter
variable {V : Type}

def Matching.asGraph (M : Matching V) : (⊤ : SimpleGraph V).Subgraph where
  verts := Set.univ
  Adj x y := M.p x = y
  adj_sub := fun {x y} h => (top_adj x y).mpr (by rintro rfl; exact M.free x h)
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun x y h => by subst y; exact M.twice x⟩

lemma Matching.perfect (M : Matching V) : M.asGraph.IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun x => ⟨M.p x,rfl,fun _ h => Eq.symm h⟩

/-- The vertices are in bijection with all perfect matchings of the complete graph. -/
noncomputable def perfectEquiv (V : Type) : Matching V ≃
    {G : (⊤ : SimpleGraph V).Subgraph // G.IsPerfectMatching} := by
  apply Equiv.ofBijective (fun M => ⟨M.asGraph,M.perfect⟩)
  constructor
  · intro M N h
    have e : M.asGraph = N.asGraph := congrArg Subtype.val h
    exact Matching.ext fun x => Eq.symm (show N.asGraph.Adj x (M.p x) by rw [← e]; rfl)
  · rintro ⟨G,hG⟩
    choose f hf hu using Subgraph.isPerfectMatching_iff.mp hG
    have hi : Function.Involutive f := fun x => (hu _ _ (hf x).symm).symm
    let M : Matching V := ⟨⟨f,f,hi,hi⟩,hi,fun x => (hf x).ne.symm⟩
    refine ⟨M,Subtype.ext (Subgraph.ext (Set.eq_univ_of_forall hG.2).symm ?_)⟩
    funext x y
    exact propext ⟨fun e => (show f x = y from e) ▸ hf x,fun h => (hu x y h).symm⟩

/-- In these coordinates each component follows L i, R (s i), L (s i), ...
A fixed point of s uses the same edge in both colors. -/
theorem chart_iff_edges {α : Type} (A B : Matching V) (s : Perm α) :
    Chart A B s ↔ ∃ e : α ⊕ α ≃ V, ∀ i,
      A.asGraph.Adj (e (.inl i)) (e (.inr i)) ∧
      B.asGraph.Adj (e (.inl i)) (e (.inr (s i))) := by
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact ⟨e,fun i => ⟨relabel_apply _ _ _,relabel_apply _ _ _⟩⟩
  rintro ⟨e,h⟩
  have ha (i) : A.p (e (.inl i)) = e (.inr i) := (h i).1
  have hb (i) : B.p (e (.inl i)) = e (.inr (s i)) := (h i).2
  refine ⟨e,relabel_eq _ _ _ ?_,relabel_eq _ _ _ ?_⟩
  · rintro (i|i)
    · exact (ha i).symm
    · rw [← ha,A.twice]; rfl
  · rintro (i|i)
    · exact (hb i).symm
    · have he := hb (s.symm i)
      rw [apply_symm_apply] at he
      rw [← he,B.twice]; rfl

lemma batch_iff {n k : ℕ} (A B : Matching V) :
    Batch n k A B ↔ ∃ t : Perm (Fin n), Chart A B t ∧
      t.partition.parts = Multiset.replicate k 2 + Multiset.replicate (n-2*k) 1 := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,h,by rw [parts_partition,← sum_cycleType,ht,Fintype.card_fin,
      Multiset.sum_replicate,smul_eq_mul,Nat.mul_comm k]⟩
  rintro ⟨t,h,ht⟩
  refine ⟨t,?_,h⟩
  rw [← filter_parts_partition_eq_cycleType,ht,Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr (by intro x hx; rw [Multiset.eq_of_mem_replicate hx]),
      Multiset.filter_eq_nil.mpr (by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; decide),
      add_zero]
end MatchingDiameter
