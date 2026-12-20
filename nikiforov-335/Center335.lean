module

public import Spectrum335

@[expose] public section
noncomputable section
open Classical SimpleGraph Matrix
namespace Trees335.Center

variable {h : ℕ} (d : Fin h → ℕ)
abbrev Leaf := Σ i, Fin (d i - 1)
abbrev Node := Fin h ⊕ Unit ⊕ Leaf d

def graph : SimpleGraph (Node d) :=
  SimpleGraph.fromRel fun
    | .inl _, .inr (.inl _) => True
    | .inl i, .inr (.inr p) => p.1 = i
    | _, _ => False

def block : Matrix (Fin h) (Unit ⊕ Leaf d) ℝ :=
  Matrix.of fun i e => match e with
    | .inl _ => 1
    | .inr p => if p.1 = i then 1 else 0

theorem adj_eq : adj (graph d) = dilation (block d) := by
  ext (i | (e | p)) (j | (r | s)) <;>
    rw [adj,adjMatrix_apply] <;> simp [graph,fromRel_adj,dilation,block,Function.swap]

theorem gram (hd : ∀ i, 1 ≤ d i) (i j : Fin h) :
    (block d * (block d)ᵀ) i j = if i = j then (d i : ℝ) else 1 := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply,block,of_apply]
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · by_cases e : i = j
    · simp [e, Nat.cast_sub (hd _)]
    · simp [e]
  · intro k _ ne; simp [ne]
  · simp

theorem size (hd : ∀ i, 1 ≤ d i) :
    Nat.card (Node d) = (∑ i, d i) + 1 := by
  have e : (∑ i, (d i - 1)) + h = ∑ i, d i := by
    have w := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => Nat.sub_add_cancel (hd i))
    simpa [Finset.sum_add_distrib] using w
  simp [Node, Leaf, Nat.card_eq_fintype_card, Fintype.card_sigma]
  omega

theorem tree : (graph d).IsTree := by
  have conn : (graph d).Connected := by
    have center (i : Fin h) : (graph d).Reachable (.inr (.inl ())) (.inl i) := by
      apply Adj.reachable
      simp [graph,fromRel_adj]
    rw [connected_iff_exists_forall_reachable]
    refine ⟨.inr (.inl ()),?_⟩
    rintro (i|u|p)
    · exact center i
    · exact Reachable.rfl
    · apply (center p.1).trans
      apply Adj.reachable
      simp [graph,fromRel_adj]
  let f : Fin h ⊕ Leaf d → Sym2 (Node d)
    | .inl i => s(.inl i,.inr (.inl ()))
    | .inr p => s(.inl p.1,.inr (.inr p))
  have sub : (graph d).edgeSet ⊆ f '' Set.univ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet]
      rcases x with i|u|p <;> rcases y with j|v|r <;>
        simp [graph,fromRel_adj]
      · exact Or.inl ⟨i,rfl⟩
      · rintro rfl; exact Or.inr ⟨r.1,r.2,rfl⟩
      · exact Or.inl ⟨j, Sym2.eq_swap⟩
      · rintro rfl; exact Or.inr ⟨p.1,p.2, Sym2.eq_swap⟩
  have bound := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_univ] at bound
  refine isTree_iff_connected_and_card.mpr ⟨conn, le_antisymm ?_
    conn.card_vert_le_card_edgeSet_add_one⟩
  apply le_trans (Nat.add_le_add_right bound 1)
  simp [Node, Nat.card_eq_fintype_card, add_comm, add_left_comm]
end Trees335.Center
