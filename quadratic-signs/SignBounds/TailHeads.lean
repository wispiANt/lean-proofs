module
public import SignBounds.TailModel
public import SignBounds.TailConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n k : ℕ}

theorem top_set (w : Fin n → ℝ) (hk : k ≤ n) :
    ∃ H : Finset (Fin n), H.card = k ∧ ∀ j ∉ H, ∀ i ∈ H, w j ≤ w i := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,h⟩ := ih (by omega)
    obtain ⟨i,hi,hi'⟩ := exists_max_image Sᶜ w (card_pos.mp (by
      rw [card_compl,hS,Fintype.card_fin]; omega))
    have hiS := mem_compl.mp hi
    refine ⟨insert i S, by rw [card_insert_of_notMem hiS,hS],?_⟩
    intro j hj l hl
    have hjS : j ∉ S := fun he => hj (mem_insert_of_mem he)
    rcases mem_insert.mp hl with rfl|hl
    · exact hi' _ (mem_compl.mpr hjS)
    · exact h _ hjS _ hl

theorem enumerate {H : Finset (Fin n)} (h : H.card = k+1) :
    ∃ e : Fin (k+1) ↪ Fin n, headSet e = H := by
  let a := (equivFinOfCardEq h).symm
  let e : Fin (k+1) ↪ Fin n := ⟨fun i => (a i).val, Subtype.val_injective.comp a.injective⟩
  refine ⟨e,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (a j).property
  · intro hi
    obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
    exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

def color (z : Cube 4) := !(z 0 ^^ z 1 ^^ z 2 ^^ z 3)
def three (z : Cube 3) := color (rep z)

theorem color_sign (z : Cube 4) :
    sign (z 0)*sign (z 1)*sign (z 2)*sign (z 3) = sign (color z) := by
  unfold color
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> norm_num [sign]

theorem color_anti (z : Cube 4) : color (anti z) = color z := by
  unfold color anti
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> rfl

theorem color_code (z : Cube 4) : three (code z) = color z := by
  have h := (code_eq z (code z)).mp rfl
  rcases h with h|h
  · exact congrArg color h.symm
  · exact (color_anti _).symm.trans (congrArg color h.symm)

theorem code_flip (z : Cube 4) (i j : Fin 4) :
    (code (flip i z) = code (flip j z) → i = j) ∧
    three (code (flip i z)) = !(three (code z)) := by
  have h : ∀ a b c d : Bool, ∀ i j : Fin 4,
      (code (flip i ![a,b,c,d]) = code (flip j ![a,b,c,d]) → i = j) ∧
      three (code (flip i ![a,b,c,d])) = !(three (code ![a,b,c,d])) := by decide +kernel
  have e : z = ![z 0,z 1,z 2,z 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact h _ _ _ _ i j

theorem head_flip (e : Fin (k+1) ↪ Fin n) (i : Fin (k+1)) (x : Cube n) :
    head e (flip (e i) x) = flip i (head e x) := by
  funext j
  simp [head,flip,e.injective.eq_iff]

theorem cell_excess (e : Fin 4 ↪ Fin n) (A : Finset (Cube n)) (u v : Cube 3) (huv : u ≠ v) :
    ∑ x ∈ A, max (K A (headSet e) x-1) 0 ≤
    4*((A.card:ℝ)-(∑ x ∈ A, mark (cell e) u x)-∑ x ∈ A, mark (cell e) v x) := by
  refine excess A (headSet e) (by simp [headSet]) (cell e) three u v huv ?_ ?_
  · intro x i hi j hj h
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    simp only [cell,head_flip] at h
    exact congrArg e ((code_flip _ a b).1 h)
  · intro x i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    rw [cell,head_flip]
    exact (code_flip _ a a).2

def omitAt (i : Fin 5) (z : Cube 5) : Cube 4 := fun j => z (i.succAbove j)

theorem common (u v : Cube 4) : ∃ i : Fin 5,
    color (omitAt i (rep u)) = color (omitAt i (rep v)) := by
  have h : ∀ a b c d : Bool, ∃ i : Fin 5,
      color (omitAt i ![false,a,b,c,d]) = true := by decide +kernel
  let w : Cube 4 := fun i => u i ^^ v i
  have hw : rep w = ![false,w 0,w 1,w 2,w 3] := by funext i; fin_cases i <;> rfl
  obtain ⟨i,hi⟩ := h (w 0) (w 1) (w 2) (w 3)
  rw [← hw] at hi
  have hw' : rep w = fun i => rep u i ^^ rep v i := by funext i; fin_cases i <;> rfl
  rw [hw'] at hi
  refine ⟨i,?_⟩
  unfold color omitAt at *
  simp only [Bool.not_eq_true'] at *
  have eq : ∀ a b c d e f g h : Bool,
      ((a ^^ e) ^^ (b ^^ f) ^^ (c ^^ g) ^^ (d ^^ h)) = false →
      (a ^^ b ^^ c ^^ d) = (e ^^ f ^^ g ^^ h) := by decide +kernel
  exact congrArg Bool.not (eq _ _ _ _ _ _ _ _ hi)

end QuadraticSigns.Tail
