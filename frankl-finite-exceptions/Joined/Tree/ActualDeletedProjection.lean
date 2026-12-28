module

public import Joined.Tree.DeletedFillLaw
public import Joined.Tree.PositiveLinearCauchy

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

private noncomputable def deleteProductAverage {α Ω : Type*} [DecidableEq α]
    (A D : Finset α) (k : ℕ) (S : Finset Ω) :
    (Ω × (Finset α × Finset α) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 o ∈ S, deletedFillAverage A D k fun P => f (o,P)
  map_add' f g := by
    change (𝔼 o ∈ S, deletedFillAverage A D k ((fun P => f (o,P))+(fun P => g (o,P)))) = _
    rw [← expect_add_distrib]
    exact expect_congr rfl fun o _ => map_add ..
  map_smul' r f := by
    change (𝔼 o ∈ S, deletedFillAverage A D k (r • fun P => f (o,P))) = _
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,← mul_expect]

set_option maxHeartbeats 950000 in
/-- Restore the original rank experiment after initial-label
deletion. A right-shift couples the two tests, and the exact
linear regression transfers the reduced-score estimate back with
a square-root error in the loss of rejection probability. -/
theorem actual_deleted_projection_transfer {α Ω : Type*} [LinearOrder α] [DecidableEq α]
    (A D : Finset α) (hAD : Disjoint A D) (k : ℕ) (hk : 0 < k) (hkA : k ≤ A.card)
    (hsep : ∀ x ∈ D, ∀ y ∈ A, x < y) (S : Finset Ω)
    (test : Ω → Finset α → Prop) [∀ o, DecidablePred (test o)]
    (hshift : ∀ o ∈ S, ∀ T ⊆ A∪D, ∀ x ∈ T, ∀ y ∈ (A∪D) \ T, x < y → test o T →
      test o (insert y (T.erase x)))
    (c : α → ℝ) (c₀ : Ω → ℝ) (hc : (∑ x ∈ A, c x)+(∑ x ∈ D, c x) = 0)
    (v e : ℝ)
    (hv : (𝔼 o ∈ S, 𝔼 X ∈ (A∪D).powersetCard k, ((∑ x ∈ X, c x)+c₀ o)^2) ≤ v)
    (hreduced : |𝔼 o ∈ S, 𝔼 Y ∈ A.powersetCard k, if ¬test o Y then
      ((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ Y, (c x-(∑ y ∈ A, c y)/(A.card : ℝ)))+c₀ o else 0| ≤ e) :
    let δ := (𝔼 o ∈ S, 𝔼 X ∈ (A∪D).powersetCard k, if ¬test o X then (1 : ℝ) else 0) -
      (𝔼 o ∈ S, 𝔼 Y ∈ A.powersetCard k, if ¬test o Y then (1 : ℝ) else 0)
    |𝔼 o ∈ S, 𝔼 X ∈ (A∪D).powersetCard k, if ¬test o X then (∑ x ∈ X, c x)+c₀ o else 0| ≤
      e+Real.sqrt (v*δ) := by
  intro δ
  let E := deleteProductAverage A D k S
  let O (P : Ω × (Finset α × Finset α)) : ℝ := if ¬test P.1 P.2.1 then 1 else 0
  let N (P : Ω × (Finset α × Finset α)) : ℝ := if ¬test P.1 P.2.2 then 1 else 0
  let Z (P : Ω × (Finset α × Finset α)) := (∑ x ∈ P.2.1, c x)+c₀ P.1
  let Z' (P : Ω × (Finset α × Finset α)) :=
    ((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ P.2.2, (c x-(∑ y ∈ A, c y)/(A.card : ℝ)))+c₀ P.1
  let G := O-N
  have hpos (F : Ω × (Finset α × Finset α) → ℝ) (hF : ∀ P, 0 ≤ F P) : 0 ≤ E F := by
    refine expect_nonneg fun o ho => deleted_fill_average_nonneg A D k _ ?_
    exact fun X hX Y hY U hU V hV => hF (o,(U∪V,Y))
  have hmono (o : Ω) (ho : o ∈ S) (X Y U V : Finset α)
      (hX : X ∈ (A∪D).powersetCard k) (hY : Y ∈ A.powersetCard k)
      (hU : U ∈ Y.powersetCard (X∩A).card) (hV : V ∈ D.powersetCard (k-(X∩A).card)) :
      test o (U∪V) → test o Y := by
    obtain ⟨hUY,hUc⟩ := mem_powersetCard.mp hU
    obtain ⟨hYA,hYc⟩ := mem_powersetCard.mp hY
    obtain ⟨hVD,hVc⟩ := mem_powersetCard.mp hV
    have hUA := hUY.trans hYA
    have hkeep : (U∪V)∩A ⊆ Y := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hUA,
        disjoint_iff_inter_eq_empty.mp (hAD.symm.mono_left hVD),union_empty]
      exact hUY
    have hcard : (U∪V).card = Y.card := by
      rw [card_union_of_disjoint (hAD.mono hUA hVD),hUc,hVc,hYc,
        Nat.add_sub_of_le (deleted_count_parts A D X hAD k hX).1]
    exact deleted_shift_transport A D (U∪V) Y hAD (union_subset_union hUA hVD) hYA
      hkeep hcard hsep (test o) (hshift o ho)
  have hδ : E (fun P => (G P)^2) = δ := by
    have hG : E (fun P => (G P)^2) = E (O-N) := by
      refine expect_congr rfl fun o ho => expect_congr rfl fun X hX =>
        expect_congr rfl fun Y hY => expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
      have h := hmono o ho X Y U V hX hY hU hV
      by_cases hu : test o (U∪V) <;> by_cases hy : test o Y
      · simp [G,O,N,hu,hy]
      · exact (hy (h hu)).elim
      · simp [G,O,N,hu,hy]
      · simp [G,O,N,hu,hy]
    rw [hG,map_sub]
    change (𝔼 o ∈ S, deletedFillAverage A D k (fun P => if ¬test o P.1 then (1 : ℝ) else 0)) -
      (𝔼 o ∈ S, deletedFillAverage A D k (fun P => if ¬test o P.2 then (1 : ℝ) else 0)) = δ
    exact congrArg₂ (· - ·)
      (expect_congr rfl fun o _ => deleted_fill_original A D hAD k hkA (fun X => if ¬test o X then (1 : ℝ) else 0))
      (expect_congr rfl fun o _ => deleted_fill_reduced A D hAD k hkA (fun Y => if ¬test o Y then (1 : ℝ) else 0))
  have hv' : E (fun P => (Z P)^2) ≤ v := by
    change (𝔼 o ∈ S, deletedFillAverage A D k (fun P => ((∑ x ∈ P.1,c x)+c₀ o)^2)) ≤ v
    refine (expect_congr rfl fun o _ => deleted_fill_original A D hAD k hkA
      (fun X => ((∑ x ∈ X,c x)+c₀ o)^2)).le.trans hv
  have hδ₀ : 0 ≤ δ := hδ ▸ hpos _ fun _ => sq_nonneg _
  have hv₀ : 0 ≤ v := (hpos _ fun _ => sq_nonneg _).trans hv'
  have hsq := positive_linear_average_cauchy E hpos Z G
  rw [hδ] at hsq
  have hdis : |E (fun P => Z P*G P)| ≤ Real.sqrt (v*δ) :=
    (Real.le_sqrt (abs_nonneg _) (mul_nonneg hv₀ hδ₀)).mpr (by
      rw [sq_abs]
      exact hsq.trans (mul_le_mul_of_nonneg_right hv' hδ₀))
  have hreg : E (fun P => Z P*N P) = E (fun P => Z' P*N P) := by
    apply expect_congr rfl
    intro o ho
    have hl : (fun P : Finset α × Finset α => Z (o,P)*N (o,P)) =
        (fun P => N (o,P)*(∑ x ∈ P.1, c x)) + (fun P => c₀ o*N (o,P)) := by
      funext P
      simp only [Pi.add_apply,Z]
      ring
    have hr : (fun P : Finset α × Finset α => Z' (o,P)*N (o,P)) =
        (fun P => N (o,P) * (((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ P.2, (c x-(∑ y ∈ A,c y)/(A.card : ℝ))))) +
          (fun P => c₀ o*N (o,P)) := by
      funext P
      simp only [Pi.add_apply,Z']
      ring
    rw [hl,hr,map_add,map_add]
    apply congrArg (· + deletedFillAverage A D k (fun P => c₀ o*N (o,P)))
    let hf (Y : Finset α) : ℝ := if ¬test o Y then 1 else 0
    exact (deleted_fill_linear_regression A D hAD k hk hkA c hc hf).trans
      (deleted_fill_reduced A D hAD k hkA (fun Y => hf Y*
        (((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ Y, (c x-(∑ y ∈ A,c y)/(A.card : ℝ)))))).symm
  have hr : |E (fun P => Z' P*N P)| ≤ e := by
    have he : E (fun P => Z' P*N P) =
        𝔼 o ∈ S, 𝔼 Y ∈ A.powersetCard k, if ¬test o Y then Z' (o,(∅,Y)) else 0 := by
      apply expect_congr rfl
      intro o _
      have ht (P : Finset α × Finset α) :
          Z' (o,P)*N (o,P) = if ¬test o P.2 then Z' (o,(∅,P.2)) else 0 := by
        by_cases hp : test o P.2 <;> simp [N,Z',hp]
      change deletedFillAverage A D k (fun P => Z' (o,P)*N (o,P)) =
        𝔼 Y ∈ A.powersetCard k, if ¬test o Y then Z' (o,(∅,Y)) else 0
      rw [funext ht]
      exact deleted_fill_reduced A D hAD k hkA (fun Y => if ¬test o Y then Z' (o,(∅,Y)) else 0)
    exact (congrArg (fun x : ℝ => |x|) he).le.trans hreduced
  have hsplit : (fun P => Z P*O P) = (fun P => Z P*N P)+(fun P => Z P*G P) := by
    funext P
    simp only [Pi.add_apply,G,Pi.sub_apply]
    ring
  have hfin : |E (fun P => Z P*O P)| ≤ e+Real.sqrt (v*δ) := by
    rw [hsplit,map_add,hreg]
    exact (abs_add_le ..).trans (add_le_add hr hdis)
  have hactual : E (fun P => Z P*O P) =
      𝔼 o ∈ S, 𝔼 X ∈ (A∪D).powersetCard k, if ¬test o X then (∑ x ∈ X, c x)+c₀ o else 0 := by
    apply expect_congr rfl
    intro o _
    have ht (P : Finset α × Finset α) :
        Z (o,P)*O (o,P) = if ¬test o P.1 then Z (o,(P.1,∅)) else 0 := by
      by_cases hp : test o P.1 <;> simp [O,Z,hp]
    change deletedFillAverage A D k (fun P => Z (o,P)*O (o,P)) =
      𝔼 X ∈ (A∪D).powersetCard k, if ¬test o X then (∑ x ∈ X,c x)+c₀ o else 0
    rw [funext ht]
    exact deleted_fill_original A D hAD k hkA (fun X => if ¬test o X then Z (o,(X,∅)) else 0)
  rwa [hactual] at hfin

end WindowTree
