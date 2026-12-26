module

public import ChanPak.DeletionSuffix

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! Guess every suffix count in binary. The final count 1 and consecutive
quotients force the entire sequence, including when the input is empty. -/
open Computability PaperLib.Computability Order
open scoped Classical
noncomputable section
namespace ChanPak.Deletion
variable {T : Type} [PartialOrder T] [Fintype T] (F : Presentation T)

def check (v : ℕ) (w : List ℕ) :=
  w.getD 0 0 = v ∧ w.getD F.n 0 = 1 ∧ ∀ i < F.n,
    (num F i : ℚ) / num F (i+1) = (w.getD i 0 : ℚ) / w.getD (i+1) 0

theorem sound {v : ℕ} {w : List ℕ} (h : check F v w) : v = linearExtensionCount T := by
  have eq (k : ℕ) (hk : k ≤ F.n) : w.getD (F.n-k) 0 = num F (F.n-k) := by
    induction k with
    | zero => simpa [num_last] using h.2.1
    | succ k ih =>
      have he := ih (by omega)
      have hi := h.2.2 (F.n-(k+1)) (by omega)
      rw [show F.n-(k+1)+1 = F.n-k by omega,he] at hi
      have hn : (num F (F.n-k) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (linearExtensionCount_pos _).ne'
      exact_mod_cast (div_left_inj₀ hn).mp hi.symm
  simpa only [Nat.sub_self,num_zero,h.1] using eq F.n le_rfl

def bound (n : ℕ) := (n+1) * (2 * (n*n+1) + 2)

theorem complete {v : ℕ} (hv : v = linearExtensionCount T) :
    ∃ w, (encodeBinaryNatList w).length ≤ bound F.n ∧ check F v w := by
  let w := (List.range (F.n+1)).map (num F)
  have get (i : ℕ) (hi : i ≤ F.n) : w.getD i 0 = num F i := by
    have hw : i < w.length := by simp [w]; omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw]
    simp [w]
  refine ⟨w,?_,by rw [get 0 (Nat.zero_le _),num_zero,hv],
    by rw [get _ le_rfl,num_last],fun i hi => ?_⟩
  · have hw : ∀ x ∈ w, x ≤ F.n.factorial := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      refine (linearExtensionCount_le_factorial _).trans (Nat.factorial_le ?_)
      rw [Nat.card_eq_fintype_card,Fintype.card_congr (labels F i).symm,Fintype.card_fin]
      omega
    have hf : F.n.factorial < 2^(F.n*F.n+1) := by
      rw [pow_succ,pow_mul]
      have hp := (Nat.factorial_le_pow F.n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le F.n)
      have := Nat.factorial_pos F.n
      omega
    apply (length_encodeBinaryNatList_le_of_forall_le w _ hw).trans
    have hl := length_encodeBinaryNat_le_of_lt_two_pow _ _ hf
    have len : w.length = F.n+1 := by simp [w]
    rw [len]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [get i hi.le,get _ hi]

end ChanPak.Deletion
