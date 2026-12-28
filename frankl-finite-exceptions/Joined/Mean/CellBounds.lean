module

public import Joined.Mean.CellSizes
public import Joined.Mean.FreeRow

@[expose] public section

/-! The three cells of a row of a leaf satisfy the likelihood bounds of (33.1), for every
design which fits. -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

namespace RowPlace

variable {D : Design b} {Q : Row b.N} {M L : ℕ} (r : RowPlace D Q M L)

theorem free_disjoint (Y : Row _) : Disjoint (Y.map r.e₂) (univ.map D.label) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h := (map_subset_map.mpr (subset_univ _) : Y.map r.e₂ ⊆ _) hx
  rw [r.map₂] at h
  exact mem_compl.mp h hy

theorem cell₀_card : r.cell₀.card = b.K+L := by
  have h := r.room₁
  have hA := r.cardA
  unfold cell₀
  rw [card_map]
  have := signedBlock_card r.A (i := (L:ℤ)) (by omega)
    (by rw [Fintype.card_fin]; omega)
  omega

theorem cell₁_card : r.cell₁.card = b.g-L := by
  have h := r.room₂
  have hB := r.cardB
  unfold cell₁
  rw [card_union_of_disjoint (disjoint_of_subset_right r.slots (r.free_disjoint _)),card_map]
  have := signedBlock_card r.B (i := -(L:ℤ)) (by omega)
    (by rw [Fintype.card_fin]; omega)
  omega

theorem cell₂_card : r.cell₂.card = b.g+M := by
  have h := r.room₂
  have hB := r.cardB
  unfold cell₂
  rw [card_union_of_disjoint (disjoint_of_subset_right r.slots (r.free_disjoint _)),card_map]
  have := signedBlock_card r.B (i := (M:ℤ)) (by omega)
    (by rw [Fintype.card_fin]; omega)
  omega

theorem marks_inner (hT : D.T ⊆ univ.map D.label) : (D.T ∩ r.cell₁).card ≤ (D.T ∩ Q).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨h₁,?_⟩
  rcases mem_union.mp h₂ with h | h
  · exact absurd (hT h₁) (disjoint_left.mp (r.free_disjoint _) h)
  · exact h

end RowPlace

/-- The sizes which enter the cell bounds; `ρ` bounds the relative number of designated
labels on both sides. -/
structure CellRoom (D : Design b) (M L : ℕ) (ρ : ℝ) : Prop where
  rows : 16 ≤ a.r
  clip : L ≤ M
  inside : 96 ≤ b.K ∧ 20*M ≤ b.K ∧ 19*(a.r*b.K) ≤ 20*b.m
  outside : 96 ≤ b.g ∧ 20*M ≤ b.g ∧ 19*(a.r*b.g) ≤ 20*b.N
  rate_nonneg : 0 ≤ ρ
  rate_le : ρ ≤ 1/36
  holes : (D.M.card:ℝ)+a.r ≤ ρ*(a.r*b.K)
  repeats : (D.T.card:ℝ)+a.r ≤ ρ*(a.r*b.g)

theorem cell_bounds (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {a : Parameters} {b : Split a} {D : Design b} {Q : Row b.N} {M L : ℕ}
      (r : RowPlace D Q M L) (ρ S : ℝ) (_ : CellRoom D M L ρ) (_ : 1 ≤ S)
      (_ : D.T ⊆ univ.map D.label) (_ : a.r*(D.T ∩ Q).card ≤ 3*D.T.card+a.r)
      (c : Fin a.n → ℝ) (X : Parts b) (_ : ∀ x, |c x| ≤ C) (_ : ∑ x, c x^2 ≤ a.r*S^2)
      (_ : NodeWeights a.r b.K D.M.card S β D.w fun x => c (X.φ x))
      (_ : NodeWeights a.r b.g D.T.card S β D.v fun x => c (X.ψ x)),
      r.CellBound (R*((ρ*S)^2+(1/S)^2)) := by
  obtain ⟨R,hR,h⟩ := design_cell C β hC hβ hβ'
  refine ⟨R,hR,?_⟩
  intro a b D Q M L r ρ S hs hS hT hQ c X hc hss hw hv
  have hsum {k : ℕ} (e : Fin k ↪ Fin a.n) : ∑ x, c (e x)^2 ≤ a.r*S^2 := by
    refine le_trans ?_ hss
    rw [← sum_map univ e fun x => c x^2]
    exact sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  obtain ⟨hr,hL,⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈,h₉,h₁₀⟩ := hs
  have c₀ := r.cell₀_card
  have c₁ := r.cell₁_card
  have c₂ := r.cell₂_card
  have hi := r.marks_inner hT
  refine ⟨?_,?_,?_⟩
  · exact h (a := D.M.card) r.cell₀ hr h₁ h₃ (by omega) (by omega) le_rfl (by omega) ρ S h₇ h₈ hS h₉
      D.w _ hw (fun x => hc _) (hsum _)
  · exact h (a := D.T.card) r.cell₁ hr h₄ h₆ (by omega) (by omega) (Nat.zero_le _)
      ((Nat.mul_le_mul_left _ hi).trans hQ) ρ S h₇ h₈ hS h₁₀ D.v _ hv (fun x => hc _) (hsum _)
  · exact h (a := D.T.card) r.cell₂ hr h₄ h₆ (by omega) (by omega) (card_le_card inter_subset_left)
      (by omega) ρ S h₇ h₈ hS h₁₀ D.v _ hv (fun x => hc _) (hsum _)

/-- One row receives at most its share of the marked repeats, plus one. -/
theorem recipient_marks (D : Design b) (hT : D.T = (univ.filter fun j : Fin D.slots =>
      j.val < D.T.card).map D.label) (hc : D.T.card ≤ D.slots) (A B : Finset ℕ)
    (hd : Disjoint A B) (hA : a.r ≤ 3*A.card) (hB : a.r ≤ 3*B.card) (hr : 0 < a.r)
    {x : ℕ} (hx : x ∈ A ∪ B) :
    a.r*(D.T ∩ nodeRecipients D.label A B {x}).card ≤ 3*D.T.card+a.r := by
  obtain ⟨-,-,-,he⟩ := node_recipients D.label A B hd (by omega) (by omega)
  obtain ⟨E,hE,hxE,hrE⟩ : ∃ E, (E = A ∨ E = B) ∧ x ∈ E ∧ a.r ≤ 3*E.card := by
    rcases mem_union.mp hx with h | h
    exacts [⟨A,Or.inl rfl,h,hA⟩,⟨B,Or.inr rfl,h,hB⟩]
  rw [he E hE {x} (singleton_subset_iff.mpr hxE)]
  obtain ⟨I,-,h⟩ := node_slots_card D.label E {x} (card_pos.mpr ⟨x,hxE⟩) (singleton_subset_iff.mpr hxE)
  have h' := (h D.T.card hc).2
  rw [← hT,card_singleton,one_mul] at h'
  have hdiv := Nat.div_mul_le_self D.T.card E.card
  calc _ ≤ a.r*(D.T.card/E.card+1) := Nat.mul_le_mul_left _ h'
    _ = a.r*(D.T.card/E.card)+a.r := by ring
    _ ≤ 3*E.card*(D.T.card/E.card)+a.r := by gcongr
    _ = 3*(D.T.card/E.card*E.card)+a.r := by ring
    _ ≤ _ := by omega

/-- The two parts of the root have at least a third of the rows each. -/
theorem root_split {D : Design b} {X : Parts b} {B : Family a.n} {p : PrecisionScore a.n}
    {k : Constants} {t : Tree D X B p k} (h : t.Good) (hr : 16 ≤ a.r) (hq : 20 ≤ a.r/k.Q) :
    Disjoint (t.left t.root).1 (t.right t.root).1 ∧
      (t.left t.root).1 ∪ (t.right t.root).1 = range a.r ∧
      a.r ≤ 3*(t.left t.root).1.card ∧ a.r ≤ 3*(t.right t.root).1.card := by
  classical
  obtain ⟨-,hV,-,-,-,hU,hf,-⟩ := h.layout
  have hroot : t.root ∈ t.internal := by
    by_contra hn
    have hv : t.root ∉ t.leaves := fun hv => by
      have := (hV _ hv).1
      simp only [Tree.root,card_range] at this
      omega
    have := hf fun i => if i = t.root then 1 else 0
    rw [sum_ite_eq',sum_ite_eq',ite_eq_right hn,ite_eq_right hv,ite_eq_left rfl] at this
    have h₀ : 0 ≤ ∑ i ∈ t.internal, ((if t.left i = t.root then (1:ℝ) else 0) +
        if t.right i = t.root then 1 else 0) :=
      sum_nonneg fun i _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    linarith
  obtain ⟨hd,hu,-,-,-,-,-,-,-,-,-,h20⟩ := hU _ hroot
  obtain ⟨-,-,h₁,h₂⟩ := h20 hq
  have hc := card_union_of_disjoint hd
  rw [hu] at hc
  have : (t.root).1.card = a.r := card_range _
  exact ⟨hd,hu,by omega,by omega⟩

end WindowMean
