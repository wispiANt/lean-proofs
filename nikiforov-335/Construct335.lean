module

public import Foundation

@[expose] public section
noncomputable section
open Classical SimpleGraph
namespace Trees335

theorem vert_size {H E : Type} [Fintype H] [Fintype E] (l : H → ℕ) :
    Nat.card (Vert H E l) = Fintype.card H + (Fintype.card E + ∑ i, l i) := by
  simp [Vert, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma]

namespace Odd
variable {s m : ℕ}

theorem prefix_card {k : ℕ} (h : k ≤ s) :
    (Finset.univ.filter (fun i : Fin s => i.val < k)).card = k := by
  rcases h.eq_or_lt with rfl | lt
  · simp
  · have eq : Finset.univ.filter (fun i : Fin s => i.val < k) = Finset.Iio (⟨k,lt⟩ : Fin s) := by
      ext i
      simp [Fin.lt_def]
    rw [eq, Fin.card_Iio]

theorem graph_size (ok : feasible s m) :
    Nat.card (Vert (Option (Fin s)) (Connector s m) (leaves s m)) = m + 1 := by
  obtain ⟨_,_,_,_,total,bc,cs,big,low,_⟩ := ok
  have con : Fintype.card (Connector s m) = s - b s m := by
    rw [Fintype.card_subtype]
    have eq : (fun i : Fin s => b s m ≤ i.val) = (fun i => ¬ i.val < b s m) :=
      funext fun _ => propext not_lt.symm
    simp only [eq]
    have a := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin s => i.val < b s m)
    rw [prefix_card (bc.trans cs), Finset.card_univ, Fintype.card_fin] at a
    omega
  have sum : (∑ i : Fin s, leaves s m (some i)) + s + b s m = s*q s m + c s m := by
    have per (i : Fin s) : leaves s m (some i) + 1 + (if i.val < b s m then 1 else 0) =
        q s m + (if i.val < c s m then 1 else 0) := by
      simp only [leaves]
      split_ifs <;> omega
    have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => per i)
    simpa only [Finset.sum_add_distrib, ← Finset.card_filter, prefix_card (bc.trans cs),
      prefix_card cs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] using eq
  rw [vert_size, Fintype.card_option, Fintype.card_fin, con, Fintype.sum_option]
  simp only [leaves]
  simp only [leaves] at sum
  omega
end Odd

namespace Pair
variable {h : ℕ} {P : Pair h}

theorem edge_card (P : Pair h) : Fintype.card P.Edge = P.T.edgeFinset.card := by
  let e : P.Edge → P.T.edgeSet := fun a => ⟨s(a.val.1,a.val.2), a.property.2⟩
  rw [edgeFinset_card]
  apply Fintype.card_congr (Equiv.ofBijective e _)
  constructor
  · intro a b he
    have eq : s(a.val.1,a.val.2) = s(b.val.1,b.val.2) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp eq with ⟨x,y⟩|⟨x,y⟩
    · exact Subtype.ext (Prod.ext x y)
    have ha := a.property.1
    have hb := b.property.1
    omega
  · rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ i j =>
      have adj := P.T.mem_edgeSet.mp hz
      rcases lt_or_gt_of_ne adj.ne with a|a
      · exact ⟨⟨(i,j),a,adj⟩,rfl⟩
      exact ⟨⟨(j,i),a,adj.symm⟩,Subtype.ext (Sym2.eq_swap)⟩

theorem graph_size {t q : ℕ} (hp : P.eligible t) (hq : h ≤ q) :
    Nat.card (Vert (Fin h) P.Edge (fun i => q + P.mark i - P.T.degree i)) =
      h*q + t + 1 := by
  have bound (i : Fin h) : P.T.degree i < h := by simpa using P.T.degree_lt_card_verts i
  have sum : (∑ i, (q + P.mark i - P.T.degree i)) + (∑ i, P.T.degree i) = h*q + t := by
    rw [← Finset.sum_add_distrib]
    have eq (i : Fin h) : q + P.mark i - P.T.degree i + P.T.degree i = q + P.mark i :=
      Nat.sub_add_cancel (by have := bound i; omega)
    simp_rw [eq, Finset.sum_add_distrib]
    simp [mark, hp.2]
  rw [P.T.sum_degrees_eq_twice_card_edges] at sum
  have tree := hp.1.card_edgeFinset
  rw [Fintype.card_fin] at tree
  rw [vert_size, edge_card, Fintype.card_fin]
  omega

abbrev Nodes (P : Pair h) (q : ℕ) :=
  Vert (Fin h) P.Edge (fun i => q + P.mark i - P.T.degree i)

theorem connector_adj (P : Pair h) (q : ℕ) (i : Fin h) (e : P.Edge)
    (endpt : e.val.1 = i ∨ e.val.2 = i) :
    (P.graph q).Adj (.inl i) (.inr (.inl e)) := by
  exact (fromRel_adj _ _ _).mpr ⟨by simp, Or.inl endpt⟩

theorem lift_reach (P : Pair h) (q : ℕ) {i j : Fin h} (e : P.T.Adj i j) :
    (P.graph q).Reachable (.inl i) (.inl j) := by
  rcases lt_or_gt_of_ne e.ne with a|a
  · let w : P.Edge := ⟨(i,j),a,e⟩
    exact (P.connector_adj q i w (.inl rfl)).reachable.trans
      (P.connector_adj q j w (.inr rfl)).symm.reachable
  · let w : P.Edge := ⟨(j,i),a,e.symm⟩
    exact (P.connector_adj q i w (.inr rfl)).reachable.trans
      (P.connector_adj q j w (.inl rfl)).symm.reachable

theorem graph_connected (ht : P.T.Connected) (q : ℕ) : (P.graph q).Connected := by
  have paths (i j : Fin h) : (P.graph q).Reachable (.inl i) (.inl j) := by
    obtain ⟨w⟩ := ht i j
    induction w with
    | nil => exact Reachable.rfl
    | cons e _ ih => exact (P.lift_reach q e).trans ih
  obtain ⟨i⟩ := ht.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl i, ?_⟩
  rintro (j | e | p)
  · exact paths i j
  · exact (paths i e.val.1).trans (P.connector_adj q _ e (.inl rfl)).reachable
  · apply (paths i p.1).trans
    apply Adj.reachable
    exact (fromRel_adj _ _ _).mpr ⟨by simp, Or.inl rfl⟩

theorem graph_tree (ht : P.T.IsTree) (q : ℕ) : (P.graph q).IsTree := by
  let L := Σ i, Fin (q + P.mark i - P.T.degree i)
  let F : P.Edge ⊕ P.Edge ⊕ L → Sym2 (P.Nodes q)
    | .inl e => s(.inl e.val.1,.inr (.inl e))
    | .inr (.inl e) => s(.inl e.val.2,.inr (.inl e))
    | .inr (.inr p) => s(.inl p.1,.inr (.inr p))
  have sub : (P.graph q).edgeSet ⊆ F '' Set.univ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet]
      intro he
      rcases (fromRel_adj _ _ _).mp he with ⟨_,hxy|hyx⟩
      · rcases x with i|w <;> rcases y with j|e|p <;> try contradiction
        · change e.val.1 = i ∨ e.val.2 = i at hxy
          rcases hxy with rfl|rfl
          · exact ⟨.inl e, Set.mem_univ _, rfl⟩
          · exact ⟨.inr (.inl e), Set.mem_univ _, rfl⟩
        · change p.1 = i at hxy
          subst i
          exact ⟨.inr (.inr p), Set.mem_univ _, rfl⟩
      · rw [Sym2.eq_swap]
        rcases y with i|w <;> rcases x with j|e|p <;> try contradiction
        · change e.val.1 = i ∨ e.val.2 = i at hyx
          rcases hyx with rfl|rfl
          · exact ⟨.inl e, Set.mem_univ _, rfl⟩
          · exact ⟨.inr (.inl e), Set.mem_univ _, rfl⟩
        · change p.1 = i at hyx
          subst i
          exact ⟨.inr (.inr p), Set.mem_univ _, rfl⟩
  have bound := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_univ] at bound
  have conn := graph_connected ht.connected q
  refine isTree_iff_connected_and_card.mpr ⟨conn, le_antisymm ?_
    conn.card_vert_le_card_edgeSet_add_one⟩
  apply le_trans (Nat.add_le_add_right bound 1)
  have tree := ht.card_edgeFinset
  simp only [Fintype.card_fin] at tree
  change Nat.card (P.Edge ⊕ P.Edge ⊕ L) + 1 ≤ Nat.card (Fin h ⊕ P.Edge ⊕ L)
  simp only [Fintype.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin, edge_card]
  omega
end Pair
end Trees335
