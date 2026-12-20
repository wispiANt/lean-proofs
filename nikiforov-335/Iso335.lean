module

public import Even335
public import Forest335
public import Construct335

@[expose] public section

noncomputable section
open SimpleGraph Classical Finset
namespace Trees335

section Model
variable {H E : Type} (l : H → ℕ)

def hubSet (E : Type) (l : H → ℕ) : Set (Vert H E l) := Set.range Sum.inl

def label (E : Type) (l : H → ℕ) : H ≃ hubSet E l :=
  Equiv.ofInjective Sum.inl Sum.inl_injective

private def outsideEquiv (E : Type) (l : H → ℕ) :
    (E ⊕ (Σ i, Fin (l i))) ≃ ↥((hubSet E l)ᶜ) :=
  Equiv.ofBijective (fun a => ⟨.inr a,by simp [hubSet]⟩) (by
    constructor
    · exact fun _ _ eq => Sum.inr.inj (congrArg Subtype.val eq)
    · rintro ⟨i|a,h⟩
      · exact (h ⟨i,rfl⟩).elim
      exact ⟨a,rfl⟩)

variable (D : H → H → Prop) (f : E → H × H)

theorem hubSet_cover : (build D f l).IsVertexCover (hubSet E l) := by
  rintro (i|x) (j|y) e
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩
  · cases x <;> cases y <;> simp [build] at e

theorem hubSet_direct (i j : H) :
    (build D f l).Adj (label E l i) (label E l j) ↔ i ≠ j ∧ (D i j ∨ D j i) := by
  change (build D f l).Adj (.inl i) (.inl j) ↔ _
  simp [build,fromRel_adj]

theorem hubSet_link {i j : H} (ne : i ≠ j) :
    (hubGraph (hubSet E l) (build D f l)).Adj (label E l i) (label E l j) ↔
      ∃ e, ((f e).1 = i ∨ (f e).2 = i) ∧ ((f e).1 = j ∨ (f e).2 = j) := by
  constructor
  · rintro ⟨_,⟨v,hv⟩,a,b⟩
    change (build D f l).Adj (.inl i) v at a
    change (build D f l).Adj (.inl j) v at b
    rcases v with x|e|p
    · exact (hv ⟨x,rfl⟩).elim
    · exact ⟨e,by simpa [build,fromRel_adj] using a,by simpa [build,fromRel_adj] using b⟩
    · simp [build,fromRel_adj] at a b
      exact (ne (a.symm.trans b)).elim
  · rintro ⟨e,a,b⟩
    refine ⟨(label E l).injective.ne ne, outsideEquiv E l (.inl e),?_,?_⟩
    · change (build D f l).Adj (.inl i) (.inr (.inl e))
      simpa [build,fromRel_adj] using a
    · change (build D f l).Adj (.inl j) (.inr (.inl e))
      simpa [build,fromRel_adj] using b

variable [Fintype H] [Fintype E]

theorem hubSet_degree (i : H) :
    outside (hubSet E l) (build D f l) (label E l i) =
    (∑ e, if (f e).1 = i ∨ (f e).2 = i then 1 else 0) + l i := by
  let g (y : ↥((hubSet E l)ᶜ)) := if (build D f l).Adj (.inl i) y then (1 : ℕ) else 0
  have eq : outside (hubSet E l) (build D f l) (label E l i) = ∑ y, g y := by
    simp only [g,Finset.sum_boole,Nat.cast_id]
    rfl
  rw [eq, ← Equiv.sum_comp (outsideEquiv E l) g, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change (if (build D f l).Adj (.inl i) (.inr (.inl e)) then 1 else 0) = _
    simp [build,fromRel_adj]
  · have val (j : H) (k : Fin (l j)) :
        g (outsideEquiv E l (.inr ⟨j,k⟩)) = if j = i then 1 else 0 := by
      change (if (build D f l).Adj (.inl i) (.inr (.inr ⟨j,k⟩)) then 1 else 0) = _
      simp [build,fromRel_adj]
    simp_rw [val]
    simp

theorem hubSet_low (y : ↥((hubSet E l)ᶜ)) : (build D f l).degree y.val ≤ 2 := by
  rw [degree_of_outside _ (hubSet_cover l D f), ← Equiv.sum_comp (label E l)]
  obtain ⟨z,rfl⟩ := (outsideEquiv E l).surjective y
  rcases z with e|p
  · have eq (i : H) : (build D f l).Adj (label E l i) (outsideEquiv E l (.inl e)) ↔
        (f e).1 = i ∨ (f e).2 = i := by
      change (build D f l).Adj (.inl i) (.inr (.inl e)) ↔ _
      simp [build,fromRel_adj]
    simp_rw [eq]
    apply le_trans (b := ∑ i : H, ((if (f e).1 = i then 1 else 0) +
      (if (f e).2 = i then 1 else 0)))
    · apply Finset.sum_le_sum
      intro i _
      split_ifs <;> grind
    simp [Finset.sum_add_distrib]
  · have eq (i : H) : (build D f l).Adj (label E l i) (outsideEquiv E l (.inr p)) ↔
        p.1 = i := by
      change (build D f l).Adj (.inl i) (.inr (.inr p)) ↔ _
      simp [build,fromRel_adj]
    simp_rw [eq]
    simp
end Model

section
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}
  {C : Set V} {D : Set W}

/-- A common index set allows the recovered hubs to be compared directly
with the chosen labels of a model. -/
theorem labeled_reconstruct
    (cover : G.IsVertexCover C) (other : K.IsVertexCover D)
    (tree : G.IsTree) (model : K.IsTree)
    (x : I ≃ C) (y : I ≃ D) (size : Fintype.card V = Fintype.card W)
    (low : ∀ v : ↥(Cᶜ), G.degree v.val ≤ 2)
    (low' : ∀ v : ↥(Dᶜ), K.degree v.val ≤ 2)
    (direct : ∀ i j, K.Adj (y i) (y j) ↔ G.Adj (x i) (x j))
    (degrees : ∀ i, outside C G (x i) = outside D K (y i))
    (links : ∀ i j, i ≠ j →
      ((hubGraph C G).Adj (x i) (x j) ↔ (hubGraph D K).Adj (y i) (y j))) :
    Nonempty (G ≃g K) := by
  apply gram_reconstruct cover other (x.symm.trans y) size low low'
  · intro i j
    simpa using direct (x.symm i) (x.symm j)
  · intro i j
    obtain ⟨a,rfl⟩ := x.surjective i
    obtain ⟨b,rfl⟩ := x.surjective j
    rw [shared_entry C tree.isAcyclic, shared_entry D model.isAcyclic]
    by_cases ne : a = b
    · subst b
      simp [degrees]
    simp [ne, links a b ne]
end

namespace Pair
variable {h t : ℕ} (P : Pair h) (q : ℕ)

abbrev hubs : Set (P.Nodes q) :=
  hubSet P.Edge (fun i => q + P.mark i - P.T.degree i)

abbrev labels : Fin h ≃ P.hubs q :=
  label P.Edge (fun i => q + P.mark i - P.T.degree i)

theorem model_degree (hq : h ≤ q) (i : Fin h) :
    outside (P.hubs q) (P.graph q) (P.labels q i) = q + P.mark i := by
  unfold hubs graph labels
  rw [hubSet_degree]
  apply Eq.trans (b := P.T.degree i + (q + P.mark i - P.T.degree i))
  · apply congrArg (fun n => n + (q + P.mark i - P.T.degree i))
    refine Eq.trans ?_ (P.incident_count i)
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> rfl
  have : P.T.degree i < h := by simpa using P.T.degree_lt_card_verts i
  omega

theorem model_link {i j : Fin h} (ne : i ≠ j) :
    (hubGraph (P.hubs q) (P.graph q)).Adj (P.labels q i) (P.labels q j) ↔ P.T.Adj i j := by
  unfold hubs graph labels
  rw [hubSet_link _ _ _ ne]
  constructor
  · rintro ⟨⟨⟨a,b⟩,_,edge⟩,a1,a2⟩
    change a = i ∨ b = i at a1
    change a = j ∨ b = j at a2
    change P.T.Adj a b at edge
    rcases a1 with rfl|rfl <;> rcases a2 with rfl|rfl <;>
      first | exact edge | exact edge.symm | exact (ne rfl).elim
  · intro edge
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨⟨(i,j),lt,edge⟩,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨⟨(j,i),gt,edge.symm⟩,Or.inr rfl,Or.inl rfl⟩

theorem reconstruct {V : Type} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (hp : P.eligible t) (hq : h ≤ q) (size : Fintype.card V = h*q+t+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C)
    (x : Fin h ≃ C)
    (low : ∀ v : ↥(Cᶜ), G.degree v.val ≤ 2)
    (direct : ∀ i j, ¬ G.Adj (x i) (x j))
    (degrees : ∀ i, outside C G (x i) = q + P.mark i)
    (links : ∀ i j, (hubGraph C G).Adj (x i) (x j) ↔ P.T.Adj i j) :
    Nonempty (G ≃g P.graph q) := by
  refine labeled_reconstruct cover (hubSet_cover _ _ _) tree (graph_tree hp.1 q)
    x (P.labels q) ?_ low (hubSet_low _ _ _) ?_ ?_ ?_
  · rw [size, ← Nat.card_eq_fintype_card (α := P.Nodes q)]
    exact (graph_size hp hq).symm
  · intro i j
    exact iff_of_false (by change ¬ (P.graph q).Adj (.inl i) (.inl j); simp [graph, build])
      (direct i j)
  · intro i
    rw [P.model_degree q hq, degrees]
  · intro i j ne
    rw [P.model_link q ne,links]
end Pair

namespace Odd
variable (s m : ℕ)
abbrev hubs : Set (Node s m) := hubSet (Connector s m) (leaves s m)
abbrev labels := label (Connector s m) (leaves s m)

def target : Option (Fin s) → ℕ
  | none => a s m + b s m
  | some i => if i.val < b s m then q s m - 1
              else q s m + if i.val < c s m then 1 else 0

theorem model_degree (ok : feasible s m) (i : Option (Fin s)) :
    outside (hubs s m) (graph s m) (labels s m i) = target s m i := by
  unfold hubs graph labels
  rw [hubSet_degree]
  obtain ⟨_,_,_,_,_,bc,cs,big,low,_⟩ := ok
  cases i with
  | none =>
    have con : Fintype.card (Connector s m) = s - b s m := by
      rw [Fintype.card_subtype]
      have eq : (fun i : Fin s => b s m ≤ i.val) = (fun i => ¬ i.val < b s m) :=
        funext fun _ => propext not_lt.symm
      simp only [eq]
      have a := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin s => i.val < b s m)
      rw [prefix_card (bc.trans cs), Finset.card_univ, Fintype.card_fin] at a
      omega
    simp [target,leaves,con]
    omega
  | some j =>
    have count : (∑ e : Connector s m, if e.val = j then (1 : ℕ) else 0) =
        if j.val < b s m then 0 else 1 := by
      split
      · exact Finset.sum_eq_zero fun e _ => by
          have : e.val ≠ j := fun eq => by have := e.property; rw [eq] at this; omega
          simp [this]
      · have h : b s m ≤ j.val := by omega
        have iff (e : Connector s m) : e.val = j ↔ e = ⟨j,h⟩ := ⟨fun eq => Subtype.ext eq, fun eq => congrArg Subtype.val eq⟩
        simp [iff]
    simp only [reduceCtorEq, false_or, Option.some.injEq, count, leaves,target]
    split_ifs <;> omega

theorem model_direct (i j : Option (Fin s)) :
    (graph s m).Adj (labels s m i) (labels s m j) ↔
      (i = none ∧ ∃ r, j = some r ∧ r.val < b s m) ∨
      (j = none ∧ ∃ r, i = some r ∧ r.val < b s m) := by
  unfold graph labels
  rw [hubSet_direct]
  cases i <;> cases j <;> simp

theorem model_center (i : Fin s) :
    (hubGraph (hubs s m) (graph s m)).Adj (labels s m (some i)) (labels s m none) ↔
      b s m ≤ i.val := by
  unfold graph labels hubs
  rw [hubSet_link _ _ _ (by simp)]
  simp

theorem model_separate (i j : Fin s) :
    ¬ (hubGraph (hubs s m) (graph s m)).Adj (labels s m (some i)) (labels s m (some j)) := by
  by_cases eq : i = j
  · simp [eq]
  unfold graph labels hubs
  rw [hubSet_link _ _ _ (by simp [eq])]
  simp [eq]

theorem reconstruct {V : Type} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (ok : feasible s m) (size : Fintype.card V = m + 1)
    (ht : G.IsTree) (cover : G.IsVertexCover C) (x : Option (Fin s) ≃ C)
    (direct : ∀ i, G.Adj (x none) (x (some i)) ↔ i.val < b s m)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j)))
    (separate : ∀ i j, ¬ (hubGraph C G).Adj (x (some i)) (x (some j)))
    (degrees : ∀ i, outside C G (x i) = target s m i) :
    Nonempty (G ≃g graph s m) := by
  have high : ∀ i j : C, i ≠ x none → j ≠ x none → ¬G.Adj i j := by
    intro i j hi hj
    obtain ⟨_|a,rfl⟩ := x.surjective i
    · contradiction
    obtain ⟨_|b,rfl⟩ := x.surjective j
    · contradiction
    exact noHigh a b
  have diff : ∀ i j : C, i ≠ x none → j ≠ x none → ¬(hubGraph C G).Adj i j := by
    intro i j hi hj
    obtain ⟨_|a,rfl⟩ := x.surjective i
    · contradiction
    obtain ⟨_|b,rfl⟩ := x.surjective j
    · contradiction
    exact separate a b
  have star (i : Fin s) : (hubGraph C G).Adj (x (some i)) (x none) ↔ b s m ≤ i.val := by
    rw [high_to_center ht cover _ high diff _ (by simp), G.adj_comm, direct]
    exact not_lt
  refine labeled_reconstruct cover (hubSet_cover _ _ _) ht (tree s m)
    x (labels s m) ?_ (high_separation_degree cover _ diff) (hubSet_low _ _ _) ?_ ?_ ?_
  · rw [size, ← Nat.card_eq_fintype_card (α := Node s m)]
    exact (graph_size ok).symm
  · intro i j
    rw [model_direct]
    cases i <;> cases j <;> simp [noHigh,direct]
    rw [G.adj_comm,direct]
  · intro i
    rw [degrees,model_degree s m ok]
  · intro i j ne
    cases i <;> cases j
    · contradiction
    · rw [(hubGraph C G).adj_comm, (hubGraph (hubs s m) (graph s m)).adj_comm, star, model_center]
    · rw [star,model_center]
    · exact iff_of_false (separate _ _) (model_separate s m _ _)
end Odd
end Trees335
