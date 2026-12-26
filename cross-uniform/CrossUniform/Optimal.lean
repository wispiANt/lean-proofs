module

public import CrossUniform.Cells
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace CrossUniform

variable {n k t j : ℕ} {S T : Finset (Fin n)}

theorem adjacent (ht : 1 ≤ t) (hj : t+j < k)
    (hs : S.card = t+2*j) (hu : T.card = t+2*(j+1)) (hst : S ⊆ T) :
    (model k t (j+1) T).card + S.card.choose (t+j) * (n-T.card).choose (k-t-j) =
    (model k t j S).card + S.card.choose (t+j-1) * (n-T.card).choose (k-t-j-1) := by
  have hc : (T \ S).card = 2 := by rw [card_sdiff_of_subset hst]; omega
  have part (X : Finset (Fin n)) : (X ∩ T).card = (X ∩ S).card + (X ∩ (T \ S)).card := by
    have hh := partition_card hst X
    have hi := card_sdiff_add_card_inter X T
    omega
  have gain : model k t (j+1) T \ model k t j S = cell S T (T \ S) (t+j-1) (k-t-j-1) := by
    ext X
    rw [cell_iff hst Subset.rfl]
    have eq : X ∩ (T \ S) = T \ S ↔ (X ∩ (T \ S)).card = 2 := by
      exact ⟨fun e => by rw [e,hc],fun h => eq_of_subset_of_card_le inter_subset_right (by omega)⟩
    rw [eq]
    have := partition_card hst X
    have := part X
    have := card_le_card (show X ∩ (T \ S) ⊆ T \ S from inter_subset_right)
    simp only [mem_sdiff,model,mem_filter,mem_layer]
    omega
  have loss : model k t j S \ model k t (j+1) T = cell S T ∅ (t+j) (k-t-j) := by
    ext X
    rw [cell_iff hst (empty_subset _),← card_eq_zero]
    have := partition_card hst X
    have := part X
    simp only [mem_sdiff,model,mem_filter,mem_layer]
    omega
  have h1 := card_sdiff_add_card_inter (model k t (j+1) T) (model k t j S)
  have h2 := card_sdiff_add_card_inter (model k t j S) (model k t (j+1) T)
  rw [gain,cell_card hst Subset.rfl] at h1
  rw [loss,cell_card hst (empty_subset _),inter_comm] at h2
  omega

theorem adjacent_sign (ht : 1 ≤ t) (hj : t+j < k) (hn : 2*k < n+t)
    (hs : S.card = t+2*j) (hu : T.card = t+2*(j+1)) (hst : S ⊆ T) :
    let p := (t-1)*(k-t+1)
    let q := t+(n+t-2*k)-2
    ((j+1)*q ≤ p → (model k t j S).card ≤ (model k t (j+1) T).card) ∧
    (p ≤ (j+1)*q → (model k t (j+1) T).card ≤ (model k t j S).card) := by
  have h := adjacent ht hj hs hu hst
  let a := t+j-1
  let b := k-t-j-1
  let u := n+t-2*k-1
  let v := t-1
  have ea : t+j = a+1 := by unfold a; omega
  have eb : k-t-j = b+1 := by unfold b; omega
  have e1 := Nat.choose_succ_right_eq S.card a
  have e2 := Nat.choose_succ_right_eq (n-T.card) b
  have ea' : a = v+j := by unfold a v; omega
  have e3 : S.card-a = j+1 := by unfold a; omega
  have e4 : n-T.card-b = u+b+1 := by unfold b u; omega
  rw [e3] at e1
  rw [e4] at e2
  let D := S.card.choose a * (n-T.card).choose b
  let L := S.card.choose (a+1) * (n-T.card).choose (b+1)
  have id : L*((a+1)*(b+1)) = D*((j+1)*(u+b+1)) := by
    unfold L D
    rw [mul_mul_mul_comm,e1,e2,mul_mul_mul_comm]
  have eq : (j+1)*(u+b+1) + v*(k-t+1) =
      (a+1)*(b+1) + (j+1)*(t+(n+t-2*k)-2) := by
    rw [show k-t+1 = b+j+2 by unfold b; omega,
      show t+(n+t-2*k)-2 = v+u by unfold v u; omega,ea']
    ring
  change _ + S.card.choose (t+j) * (n-T.card).choose (k-t-j) = _ + D at h
  rw [ea,eb] at h
  have hp : 0 < (a+1)*(b+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change _ + L = _ + D at h
  dsimp only
  change ((j+1)*_ ≤ v*(k-t+1) → _) ∧ (v*(k-t+1) ≤ (j+1)*_ → _)
  constructor
  · intro hx
    have hl : L ≤ D := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [id]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · intro hx
    have hl : D ≤ L := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [id]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

theorem adjacent_any (ht : 1 ≤ t) (hj : t+j < k) (hn : 2*k < n+t)
    (hs : S.card = t+2*j) (hu : T.card = t+2*(j+1)) :
    let p := (t-1)*(k-t+1)
    let q := t+(n+t-2*k)-2
    ((j+1)*q ≤ p → (model k t j S).card ≤ (model k t (j+1) T).card) ∧
    (p ≤ (j+1)*q → (model k t (j+1) T).card ≤ (model k t j S).card) := by
  obtain ⟨U,hU,he⟩ := exists_subset_card_eq (show t+2*j ≤ T.card by omega)
  rw [model_card_eq k t j (hs.trans he.symm)]
  exact adjacent_sign ht hj hn he hu hU

theorem optimal_size (ht : 1 ≤ t) (hk : t ≤ k) (hn : 2*k < n+t)
    (ho : optimal n k t j) (hs : S.card = t+2*j) :
    (model k t j S).card = C n k t := by
  obtain ⟨hj,hlo,hhi⟩ := ho
  apply le_antisymm (model_le_C hj hs)
  let q := t+(n+t-2*k)-2
  have fit (i : ℕ) (hi : i ≤ k-t) : ∃ U : Finset (Fin n), U.card = t+2*i := by
    obtain ⟨U,hu⟩ := layer_nonempty (show t+2*i ≤ n by omega)
    exact ⟨U,mem_layer.mp hu⟩
  have left (d : ℕ) : ∀ i, i+d = j → ∀ U : Finset (Fin n), U.card = t+2*i →
      (model k t i U).card ≤ (model k t j S).card := by
    induction d with
    | zero =>
      intro i hi U hu
      have : i = j := by omega
      subst i
      exact (model_card_eq k t j (hu.trans hs.symm)).le
    | succ d ih =>
      intro i hi U hu
      obtain ⟨V,hv⟩ := fit (i+1) (by omega)
      exact le_trans ((adjacent_any ht (by omega : t+i < k) hn hu hv).1
        ((Nat.mul_le_mul_right q (show i+1 ≤ j by omega)).trans hlo))
        (ih (i+1) (by omega) V hv)
  have right (d : ℕ) : ∀ i, j+d = i → i ≤ k-t → ∀ U : Finset (Fin n), U.card = t+2*i →
      (model k t i U).card ≤ (model k t j S).card := by
    induction d with
    | zero =>
      intro i hi _ U hu
      have : i = j := by omega
      subst i
      exact (model_card_eq k t j (hu.trans hs.symm)).le
    | succ d ih =>
      intro i hi hle U hu
      obtain ⟨V,hv⟩ := fit (j+d) (by omega)
      rw [show i = j+d+1 by omega] at hu ⊢
      exact le_trans ((adjacent_any ht (by omega : t+(j+d) < k) hn hv hu).2
        (hhi.trans (Nat.mul_le_mul_right q (by omega)))) (ih (j+d) rfl (by omega) V hv)
  apply C_le
  intro i hi U hu
  rcases le_total i j with hl | hl
  · exact left (j-i) i (by omega) U hu
  · exact right (i-j) i (by omega) hi U hu

end CrossUniform
