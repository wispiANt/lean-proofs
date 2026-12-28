module

public import Joined.Mean.DesignRow
public import Joined.Mean.RowLikelihood
public import Joined.NodeOrderUnique
public import Joined.NodeShortRead

@[expose] public section

/-! The row of a leaf in fixed positions is a chain of §30. Its cutoff is `recoveryCutoff` of
that chain, and its statistics are compared with the uniform law by the likelihood of the
three cells seen by the chain. -/

open Finset Window WindowRanks WindowTree WindowShort LastTools Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

theorem Parts.φ_eq (X : Parts b) (hm : b.m ≤ a.n) : X.φ = insideLabel hm := by
  refine node_order_unique _ _ X.mono_φ (fun x y h => h) (X.map_φ.trans ?_)
  ext x
  simp only [initialSegment,mem_filter,mem_univ,true_and,mem_map]
  exact ⟨fun h => ⟨⟨x.val,h⟩,Fin.ext rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.isLt⟩

theorem Parts.ψ_eq (X : Parts b) (hm : b.m ≤ a.n) : X.ψ = outsideLabel hm := by
  refine node_order_unique _ _ X.mono_ψ (fun x y h => Nat.add_lt_add_left h b.m) (X.map_ψ.trans ?_)
  ext x
  simp only [initialSegment,mem_compl,mem_filter,mem_univ,true_and,mem_map,not_lt]
  constructor
  · intro h
    have hx := x.isLt
    exact ⟨⟨x.val-b.m,show x.val-b.m < a.n-b.m by omega⟩,Fin.ext (Nat.add_sub_cancel' h)⟩
  · rintro ⟨y,rfl⟩
    exact Nat.le_add_right _ _

/-- The positions of one row: free sets `A, B`, repeats `Q`, and the two enumerations along
which its chain grows. -/
structure RowPlace (D : Design b) (Q : Row b.N) (M L : ℕ) where
  A : Row (D.Aᶜ.card)
  B : Row ((univ.map D.label)ᶜ.card)
  e₁ : Fin (D.Aᶜ.card) ↪ Fin b.m
  e₂ : Fin ((univ.map D.label)ᶜ.card) ↪ Fin b.N
  κ₁ : Equiv.Perm (Fin b.m)
  κ₂ : Equiv.Perm (Fin b.N)
  slots : Q ⊆ univ.map D.label
  cardA : A.card = b.K
  cardB : B.card + Q.card = b.g
  map₁ : univ.map e₁ = D.Aᶜ
  map₂ : univ.map e₂ = (univ.map D.label)ᶜ
  room₁ : M ≤ b.K ∧ b.K + L ≤ D.Aᶜ.card
  room₂ : L ≤ B.card ∧ B.card + M ≤ (univ.map D.label)ᶜ.card
  order₁ : ∀ i ∈ Icc (-(M:ℤ)) L,
    κ₁ • initialSegment b.m ((b.K:ℤ)+i).toNat = (signedBlock A i).map e₁
  order₂ : ∀ i ∈ Icc (-(M:ℤ)) L,
    κ₂ • initialSegment b.N ((b.g:ℤ)-i).toNat = (signedBlock B (-i)).map e₂ ∪ Q

theorem exists_enumeration {n k : ℕ} (S : Row n) (h : S.card = k) :
    ∃ e : Fin k ↪ Fin n, univ.map e = S :=
  ⟨(S.orderEmbOfFin h).toEmbedding,map_orderEmbOfFin_univ _ _⟩

theorem exists_place (D : Design b) {Q : Row b.N} (hQ : Q ⊆ univ.map D.label)
    (A : Row (D.Aᶜ.card)) (B : Row ((univ.map D.label)ᶜ.card)) (hA : A.card = b.K)
    (hB : B.card + Q.card = b.g) {M L : ℕ} (h₁ : M ≤ b.K) (h₂ : b.K + L ≤ D.Aᶜ.card)
    (h₃ : L ≤ B.card) (h₄ : B.card + M ≤ (univ.map D.label)ᶜ.card) :
    ∃ r : RowPlace D Q M L, r.A = A ∧ r.B = B := by
  obtain ⟨e₁,he₁⟩ := exists_enumeration D.Aᶜ rfl
  obtain ⟨e₂,he₂⟩ := exists_enumeration (univ.map D.label)ᶜ rfl
  obtain ⟨κ₁,hκ₁⟩ := exists_row_enumeration e₁ ∅ (disjoint_empty_right _) A (-(M:ℤ)) L
    (by omega) (by omega) (by rw [hA]; exact_mod_cast h₂)
  obtain ⟨κ₂,hκ₂⟩ := exists_row_enumeration e₂ Q (by
      rw [he₂]; exact disjoint_left.mpr fun x hx hy => mem_compl.mp hx (hQ hy)) B (-(L:ℤ)) M
    (by omega) (by omega) (by exact_mod_cast h₄)
  refine ⟨⟨A,B,e₁,e₂,κ₁,κ₂,hQ,hA,hB,he₁,he₂,⟨h₁,h₂⟩,⟨h₃,h₄⟩,fun i hi => ?_,fun i hi => ?_⟩,rfl,rfl⟩
  · have := hκ₁ i hi
    rw [card_empty,hA,union_empty] at this
    simpa using this
  · have := hκ₂ (-i) (by rw [mem_Icc] at hi ⊢; omega)
    rwa [show ((B.card:ℤ)+Q.card+-i) = b.g-i by rw [← hB]; push_cast; ring] at this

namespace RowPlace

variable {D : Design b} {Q : Row b.N} {M L : ℕ} (r : RowPlace D Q M L)

/-- The chain of the row for one pair of orders. -/
def chain (π : Equiv.Perm (Fin b.m)) (ρ : Equiv.Perm (Fin b.N)) : ChainOrders b :=
  (π*r.κ₁,ρ*r.κ₂)

theorem fits : ∀ i ∈ Icc (-(M:ℤ)) L, TrialFits r.A r.B i := by
  intro i hi
  rw [mem_Icc] at hi
  obtain ⟨h₁,h₂⟩ := r.room₁
  obtain ⟨h₃,h₄⟩ := r.room₂
  have hA := r.cardA
  unfold TrialFits
  constructor <;> split_ifs <;> try omega
  all_goals
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega

theorem row (X : Parts b) (hm : b.m ≤ a.n) (π ρ) {i : ℤ} (hi : i ∈ Icc (-(M:ℤ)) L) :
    (chainOfOrders (r.chain π ρ)).row i = (π • (signedBlock r.A i).map r.e₁).map X.φ ∪
      (ρ • ((signedBlock r.B (-i)).map r.e₂ ∪ Q)).map X.ψ := by
  rw [chain_row_prefix hm,X.φ_eq hm,X.ψ_eq hm]
  unfold chain
  rw [orderedPrefix_smul,orderedPrefix_smul,mul_smul,mul_smul,r.order₁ i hi,r.order₂ i hi]

theorem uniform (F : ChainOrders b → ℝ) :
    (𝔼 π, 𝔼 ρ, F (r.chain π ρ)) = expectation univ F := by
  have : expectation (univ : Finset (ChainOrders b)) F = 𝔼 o, F o := by
    rw [expect_eq_sum_div_card]; rfl
  rw [this,← univ_product_univ,expect_product]
  refine Fintype.expect_equiv (Equiv.mulRight r.κ₁) _ _ fun π => ?_
  exact Fintype.expect_equiv (Equiv.mulRight r.κ₂) _ _ fun ρ => rfl

end RowPlace

/-- A function of the chain which sees only the rows in the clip. -/
def ClipFree (M L : ℕ) (F : ChainOrders b → ℝ) : Prop :=
  ∀ o o', (∀ i ∈ Icc (-(M:ℤ)) L, (chainOfOrders o).row i = (chainOfOrders o').row i) → F o = F o'

namespace RowPlace

variable {D : Design b} {Q : Row b.N} {M L : ℕ} (r : RowPlace D Q M L)

noncomputable def cell₀ : Row b.m := (signedBlock r.A L).map r.e₁
noncomputable def cell₁ : Row b.N := (signedBlock r.B (-(L:ℤ))).map r.e₂ ∪ Q
noncomputable def cell₂ : Row b.N := (signedBlock r.B M).map r.e₂ ∪ Q

theorem cells (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label) :
    RowCells r.cell₀ D.M r.cell₁ r.cell₂ D.T := by
  have h₀ : r.cell₀ ⊆ D.Aᶜ := r.map₁ ▸ map_subset_map.mpr (subset_univ _)
  refine ⟨disjoint_left.mpr fun x hx hy => mem_compl.mp (h₀ hy) (hM hx),
    union_subset_union_left (map_subset_map.mpr (signedBlock_mono _ (by omega))),fun x hx => ?_⟩
  by_cases hq : x ∈ Q
  · exact mem_union_left _ (mem_union_right _ hq)
  refine mem_union_right _ (mem_compl.mpr fun h => ?_)
  rcases mem_union.mp h with h | h
  · have := (map_subset_map.mpr (subset_univ _) : (signedBlock r.B M).map r.e₂ ⊆ _) h
    rw [r.map₂] at this
    exact mem_compl.mp this (hT hx)
  · exact hq h

private theorem fix_smul {n : ℕ} {g : Equiv.Perm (Fin n)} {Y : Row n} (h : ∀ x ∈ Y, g x ∈ Y) :
    g • Y = Y :=
  eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy; exact h x hx) (by rw [card_smul_finset])

theorem chainFree (X : Parts b) (hm : b.m ≤ a.n) {F : ChainOrders b → ℝ} (hF : ClipFree M L F) :
    ChainFree r.cell₀ r.cell₁ r.cell₂ fun π ρ => F (r.chain π ρ) := by
  constructor
  · intro ρ g hg π
    refine hF _ _ fun i hi => ?_
    rw [r.row X hm _ _ hi,r.row X hm _ _ hi,mul_smul,
      fix_smul (g := g) (Y := (signedBlock r.A i).map r.e₁)]
    intro x hx
    have : x ∈ r.cell₀ := map_subset_map.mpr (signedBlock_mono _ (mem_Icc.mp hi).2) hx
    rwa [hg x (by simpa using this)]
  · intro π g hg ρ
    refine hF _ _ fun i hi => ?_
    rw [r.row X hm _ _ hi,r.row X hm _ _ hi,mul_smul,
      fix_smul (g := g) (Y := (signedBlock r.B (-i)).map r.e₂ ∪ Q)]
    have hs : r.cell₁ ⊆ (signedBlock r.B (-i)).map r.e₂ ∪ Q :=
      union_subset_union_left (map_subset_map.mpr (signedBlock_mono _
        (by have := (mem_Icc.mp hi).2; omega)))
    intro x hx
    by_cases hx' : x ∈ r.cell₁
    · by_contra hn
      have h₁ : g x ∉ r.cell₁ := fun h => hn (hs h)
      have := g.injective (hg _ h₁)
      exact h₁ (by rw [this]; exact hx')
    · rwa [hg x hx']
  · intro π g hg ρ
    refine hF _ _ fun i hi => ?_
    rw [r.row X hm _ _ hi,r.row X hm _ _ hi,mul_smul,
      fix_smul (g := g) (Y := (signedBlock r.B (-i)).map r.e₂ ∪ Q)]
    intro x hx
    have : x ∈ r.cell₂ := union_subset_union_left (map_subset_map.mpr (signedBlock_mono _
      (by have := (mem_Icc.mp hi).1; omega))) hx
    rwa [hg x (by simpa using this)]

/-- The bound for the log likelihood of the three cells. -/
structure CellBound (V : ℝ) : Prop where
  inside : let ℓ := logCellLikelihood univ D.w D.M.card 0
    (𝔼 π : Equiv.Perm (Fin b.m), Real.exp (6 * (ℓ (π • r.cell₀) - 𝔼 π : Equiv.Perm (Fin b.m), ℓ (π • r.cell₀)))) ≤ Real.exp V
  inner : let ℓ := logCellLikelihood univ D.v 0 (D.T ∩ r.cell₁).card
    (𝔼 π : Equiv.Perm (Fin b.N), Real.exp (6 * (ℓ (π • r.cell₁) - 𝔼 π : Equiv.Perm (Fin b.N), ℓ (π • r.cell₁)))) ≤ Real.exp V
  outer : let ℓ := logCellLikelihood univ D.v (D.T ∩ r.cell₂ᶜ).card 0
    (𝔼 π : Equiv.Perm (Fin b.N), Real.exp (6 * (ℓ (π • r.cell₂) - 𝔼 π : Equiv.Perm (Fin b.N), ℓ (π • r.cell₂)))) ≤ Real.exp V

/-- **The return to the uniform law** for one row (33.1). -/
theorem transfer (X : Parts b) (hm : b.m ≤ a.n) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label) {V : ℝ} (hV : r.CellBound V)
    {F : ChainOrders b → ℝ} (hF : ClipFree M L F) (c : ℝ) :
    |D.tilted (fun π ρ => F (r.chain π ρ)) - expectation univ F| ≤
      Real.sqrt (Real.exp V - 1) * Real.sqrt (expectation univ fun o => (F o - c)^2) := by
  rw [← r.uniform F,← r.uniform fun o => (F o - c)^2]
  exact chain_transfer (r.cells hM hT) D.w D.v hw hv V hV.1 hV.2 hV.3 _
    (r.chainFree X hm hF) c

end RowPlace

end WindowMean
