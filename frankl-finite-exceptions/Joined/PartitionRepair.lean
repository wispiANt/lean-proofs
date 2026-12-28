module

public import Joined.PartitionCore
public import Joined.PartitionParameters
public import Joined.PartitionTransport

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace Window

def Stmt_2_16 : Prop :=
  ∀ a₀ : ℝ, 0 < a₀ → a₀ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ h k l : ℕ, 0 < h →
    ∀ A : Finset (RowPair (h*k) (h*l)), A ⊆ productSlice (h*k) (h*l) k l →
    (∀ X ∈ A, ∀ x ∈ X.1, ∀ y ∉ X.1, x < y →
      (insert y (X.1.erase x), X.2) ∈ A) →
    (∀ X ∈ A, ∀ x ∈ X.2, ∀ y ∉ X.2, x < y →
      (X.1, insert y (X.2.erase x)) ∈ A) →
    let S := productSlice (h*k) (h*l) k l
    density S (· ∉ A) ≤ τ₀ →
    (∀ y : Fin (h*k), a₀ ≤ density (S.filter fun X => y ∈ X.1) (· ∈ A)) →
    (∀ y : Fin (h*l), a₀ ≤ density (S.filter fun X => y ∈ X.2) (· ∈ A)) →
    ∃ X : Fin h → RowPair (h*k) (h*l), (∀ i, X i ∈ A) ∧
      (∀ i j, i ≠ j → PartDisjoint (X i) (X j)) ∧
      (Finset.univ.biUnion fun i => (X i).1) = Finset.univ ∧
      (Finset.univ.biUnion fun i => (X i).2) = Finset.univ

end Window

namespace WindowCompare

open Window

theorem partition_swap_slice (m n k l : ℕ) :
    (productSlice m n k l).map (Equiv.prodComm (Row m) (Row n)).toEmbedding =
      productSlice n m l k := by
  ext x
  rw [mem_map_equiv]
  simp only [productSlice, Equiv.prodComm_symm, Equiv.prodComm_apply, mem_product]
  exact and_comm

theorem partition_swap_density {m n : ℕ} (A : Finset (RowPair m n))
    (S : Finset (RowPair m n)) (pos : Bool) :
    density (S.map (Equiv.prodComm (Row m) (Row n)).toEmbedding)
      (fun X => if pos then X ∈ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding
        else X ∉ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding) =
    density S (fun X => if pos then X ∈ A else X ∉ A) := by
  classical
  simp only [density, filter_map, card_map, mem_map_equiv, Function.comp_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]

theorem partition_swap_left_link {m n k l : ℕ} (A : Finset (RowPair m n)) (y : Fin n) :
    density ((productSlice n m l k).filter (fun X => y ∈ X.1))
      (· ∈ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding) =
    density ((productSlice m n k l).filter (fun X => y ∈ X.2)) (· ∈ A) := by
  classical
  rw [← partition_swap_slice m n k l,filter_map]
  change density (((productSlice m n k l).filter (fun X => y ∈ X.2)).map
      (Equiv.prodComm (Row m) (Row n)).toEmbedding) (· ∈ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding) = _
  simpa only [ite_true] using partition_swap_density A ((productSlice m n k l).filter (fun X => y ∈ X.2)) true

theorem partition_swap_shift {m n : ℕ} (A : Finset (RowPair m n))
    (h₂ : ∀ X ∈ A, ∀ x ∈ X.2, ∀ y ∉ X.2, x < y → (X.1,insert y (X.2.erase x)) ∈ A) :
    ∀ X ∈ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding,
      ∀ x ∈ X.1, ∀ y ∉ X.1, x < y →
        (insert y (X.1.erase x),X.2) ∈ A.map (Equiv.prodComm (Row m) (Row n)).toEmbedding := by
  intro X hX x hx y hy hxy
  obtain ⟨P,hP,rfl⟩ := mem_map.mp hX
  exact mem_map.mpr ⟨_,h₂ P hP x hx y hy hxy,rfl⟩

def ProductRepairStatement : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ τ : ℝ, 0 < τ ∧
    ∀ h k l : ℕ, 0 < h →
      ∀ A : Finset (RowPair (h*k) (h*l)), A ⊆ productSlice (h*k) (h*l) k l →
        (∀ X ∈ A, ∀ x ∈ X.1, ∀ y ∉ X.1, x < y → (insert y (X.1.erase x), X.2) ∈ A) →
        (∀ X ∈ A, ∀ x ∈ X.2, ∀ y ∉ X.2, x < y → (X.1, insert y (X.2.erase x)) ∈ A) →
        let S := productSlice (h*k) (h*l) k l
        density S (· ∉ A) ≤ τ →
        (∀ y : Fin (h*k), a ≤ density (S.filter fun X => y ∈ X.1) (· ∈ A)) →
        (∀ y : Fin (h*l), a ≤ density (S.filter fun X => y ∈ X.2) (· ∈ A)) →
        ProductRepairSolution (h := h) (k := k) (l := l) A

theorem repair_partition_comparison : ProductRepairStatement := by
  classical
  intro a ha ha'
  obtain ⟨η,C,B,H,hη,hη',hB,hC,hH,hH₁,hH₂,hcut,hsmall,hsmall',hsmall'',hηa,hC₁,hC₂,hdensity,hlinks,hB₀⟩ :=
    partition_parameters a ha ha'
  refine ⟨B,hB,?_⟩
  intro h k l hh A hA h₁ h₂ S hb hx hy
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact partition_empty_right hh a A hA h₁ (hb.trans hB₀) hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let A' := A.map (Equiv.prodComm (Row (h*0)) (Row (h*l))).toEmbedding
    have ha' : A' ⊆ productSlice (h*l) (h*0) l 0 := by
      rw [← partition_swap_slice]
      exact map_subset_map.mpr hA
    have hb' : density (productSlice (h*l) (h*0) l 0) (· ∉ A') ≤ min 0.0577 (a/6) := by
      rw [← partition_swap_slice]
      exact (partition_swap_density A S false).trans_le (hb.trans hB₀)
    exact partition_solution_swap (partition_empty_right hh a A' ha' (partition_swap_shift A h₂) hb'
      (fun y => (hy y).trans_eq (partition_swap_left_link A y).symm))
  let V := (univ : Row (h*k)).map Fin.valEmbedding
  let W := (univ : Row (h*l)).map Fin.valEmbedding
  have hV : V.card = h*k := by simp [V]
  have hW : W.card = h*l := by simp [W]
  let e := (V.orderEmbOfFin hV).toEmbedding
  let g := (W.orderEmbOfFin hW).toEmbedding
  let F (P Q : Finset ℕ) := if (partitionUnmap e P, partitionUnmap g Q) ∈ A then (0 : ℝ) else 1
  have hF (P Q : Finset ℕ) : F P Q = 0 ∨ F P Q = 1 := by
    unfold F
    split <;> simp
  let t : RepairState h k l F := ⟨V,W,hV,hW,partition_transport_order hV hW A h₁ h₂⟩
  have hb' : partitionMean V W k l F ≤ B := by
    rw [partition_product_map_mean hV hW]
    change expectation S (fun P => F (P.1.map e) (P.2.map g)) ≤ B
    simpa only [F,partition_unmap_map] using
      show expectation S (fun P => if P ∈ A then (0 : ℝ) else 1) ≤ B from by
        simp only [expectation, density] at *
        simpa only [← sum_boole, ite_not] using hb
  have hD₁ := partition_transport_links hV hW hh hk A hx
  let A' := A.map (Equiv.prodComm (Row (h*k)) (Row (h*l))).toEmbedding
  have hD₂ : ∀ y ∈ W, deg W l (partitionSecondMarginal V k F) y ≤ 1-a := by
    have hy' (i : Fin (h*l)) : a ≤ density ((productSlice (h*l) (h*k) l k).filter fun P => i ∈ P.1) (· ∈ A') :=
      (hy i).trans_eq (partition_swap_left_link A i).symm
    have h := partition_transport_links hW hV hh hl A' hy'
    intro y hyW
    have he : (fun P Q => if (partitionUnmap g P,partitionUnmap e Q) ∈ A' then (0 : ℝ) else 1) =
        fun P Q => F Q P := by
      funext P Q
      have h : (partitionUnmap g P,partitionUnmap e Q) ∈ A' ↔
          (partitionUnmap e Q,partitionUnmap g P) ∈ A := mem_map_equiv
      simp only [h,F]
    dsimp only [A'] at he
    rw [he] at h
    exact h y hyW
  have hVne : V.Nonempty := card_pos.mp (by rw [hV]; positivity)
  have hWne : W.Nonempty := card_pos.mp (by rw [hW]; positivity)
  have hDelta : partitionMaxLink V W k l F ≤ 1-a :=
    max_le (hD₁ _ (partition_first_mem hVne)) (hD₂ _ (partition_first_mem hWne))
  exact partition_solution_unmap hV hW A
    (partition_core hk hl F hF ha ha' hη hη' hB hC hH hH₁ hH₂ hcut hsmall hsmall' hsmall''
      hηa hC₁ hC₂ hdensity hlinks hh t hb' hDelta)

theorem repair_partition : Window.Stmt_2_16 := repair_partition_comparison

end WindowCompare
