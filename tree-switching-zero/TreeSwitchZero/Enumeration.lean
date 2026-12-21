module

public import TreeSwitchZero.ClassificationCover

@[expose] public section


/-! Binary encodings of rooted trees. A fork adds a fresh branch on
the left to the root of the tree on the right. Splitting at a bridge
gives such an encoding without using an external enumeration theorem. -/
namespace TreeSwitchZero.Enumeration
open Finset SimpleGraph
open scoped Classical

inductive Shape
  | tip
  | fork (branch rest : Shape)
  deriving DecidableEq

open Shape

def order : Shape → ℕ
  | tip => 1
  | fork a b => order a + order b

theorem positive (a : Shape) : 0 < order a := by
  induction a with
  | tip => exact Nat.zero_lt_one
  | fork a b ia ib => rw [order]; omega

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- The partition and the complete adjacency condition across its cut. -/
inductive Realizes (G : SimpleGraph V) : Shape → V → Finset V → Prop
  | tip (r) : Realizes G .tip r {r}
  | fork {a b u r A B} (left : Realizes G a u A) (right : Realizes G b r B)
      (disj : Disjoint A B)
      (cut : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j ↔ i = u ∧ j = r) :
      Realizes G (.fork a b) r (A ∪ B)

variable {a b : Shape} {u r : V} {A B : Finset V}

theorem Realizes.root (p : Realizes G a r A) : r ∈ A := by
  induction p with
  | tip => simp
  | fork _ _ _ _ _ ih => exact mem_union_right _ ih

theorem Realizes.card (p : Realizes G a r A) : A.card = order a := by
  induction p with
  | tip => exact card_singleton _
  | fork _ _ d _ ia ib => rw [card_union_of_disjoint d, ia, ib, order]

/-- Internal connectedness in cut form. -/
def Rooted (G : SimpleGraph V) (r : V) (S : Finset V) : Prop :=
  r ∈ S ∧ ∀ T ⊆ S, T.Nonempty → r ∉ T → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ G.Adj i j

theorem Rooted.split {S : Finset V} (h : Rooted G r S) (ht : G.IsTree)
    (hS : S ≠ {r}) :
    ∃ (A B : Finset V) (u : V), S = A ∪ B ∧ Rooted G u A ∧ Rooted G r B ∧
      Disjoint A B ∧ ∀ i ∈ A, ∀ j ∈ B, G.Adj i j ↔ i = u ∧ j = r := by
  have ne : (S.erase r).Nonempty := by
    by_contra hn
    exact hS (by simpa [not_nonempty_iff_eq_empty.mp hn] using (insert_erase h.1).symm)
  obtain ⟨u,hu,v,hv,hv',e⟩ := h.2 _ (erase_subset r S) ne (notMem_erase _ _)
  have eq : v = r := by simpa [hv] using hv'
  subst v
  let H := G.deleteEdges {s(u,r)}
  let A := S.filter fun i => H.Reachable u i
  let B := S \ A
  have ua : u ∈ A := mem_filter.mpr ⟨(mem_erase.mp hu).2, Reachable.rfl⟩
  have rb : r ∈ B := mem_sdiff.mpr ⟨h.1, fun hr =>
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e)
      (mem_filter.mp hr).2⟩
  have asub : A ⊆ S := filter_subset _ _
  have bsub : B ⊆ S := sdiff_subset
  have cut : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j ↔ i = u ∧ j = r := by
    intro i hi j hj
    constructor
    · intro hij
      have same : s(i,j) = s(u,r) := by
        by_contra hn
        have he : H.Adj i j := deleteEdges_adj.mpr ⟨hij,hn⟩
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr
          ⟨bsub hj, (mem_filter.mp hi).2.trans he.reachable⟩)
      rcases Sym2.eq_iff.mp same with q | ⟨_,rfl⟩
      · exact q
      · exact ((mem_sdiff.mp hj).2 ua).elim
    · rintro ⟨rfl,rfl⟩
      exact e
  refine ⟨A,B,u,(union_sdiff_of_subset asub).symm, ⟨ua,?_⟩, ⟨rb,?_⟩,
    disjoint_sdiff, cut⟩
  · intro T hs hn hx
    obtain ⟨i,hi,j,hj,hj',e'⟩ := h.2 T (hs.trans asub) hn
      (fun hr => (mem_sdiff.mp rb).2 (hs hr))
    refine ⟨i,hi,j,?_,hj',e'⟩
    by_contra hja
    exact hx (((cut i (hs hi) j (mem_sdiff.mpr ⟨hj,hja⟩)).mp e').1 ▸ hi)
  · intro T hs hn hx
    obtain ⟨i,hi,j,hj,hj',e'⟩ := h.2 T (hs.trans bsub) hn (fun hr => hx hr)
    refine ⟨i,hi,j,mem_sdiff.mpr ⟨hj,?_⟩,hj',e'⟩
    intro hja
    exact hx (((cut j hja i (hs hi)).mp e'.symm).2 ▸ hi)

theorem Rooted.encode {S : Finset V} (h : Rooted G r S) (ht : G.IsTree) :
    ∃ t, Realizes G t r S := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases he : S = {r}
    · subst S
      exact ⟨tip,.tip r⟩
    obtain ⟨A,B,u,eq,ha,hb,d,c⟩ := h.split ht he
    subst S
    obtain ⟨a,pa⟩ := ih A ⟨subset_union_left, fun le =>
      disjoint_left.mp d (le (mem_union_right _ hb.1)) hb.1⟩ ha
    obtain ⟨b,pb⟩ := ih B ⟨subset_union_right, fun le =>
      disjoint_left.mp d ha.1 (le (mem_union_left _ ha.1))⟩ hb
    exact ⟨fork a b, .fork pa pb d c⟩

theorem encode [Fintype V] (ht : G.IsTree) (r : V) :
    ∃ t, Realizes G t r univ := by
  apply Rooted.encode _ ht
  refine ⟨mem_univ _,?_⟩
  rintro T _ ⟨i,hi⟩ hr
  obtain ⟨p⟩ := ht.connected i r
  obtain ⟨⟨⟨v,w⟩,edge⟩, -, hv, hw⟩ := p.exists_boundary_dart (T : Set V) hi hr
  exact ⟨v,hv,w,mem_univ _,hw,edge⟩

end TreeSwitchZero.Enumeration
