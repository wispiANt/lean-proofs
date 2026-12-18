module

public import FW.Padding

@[expose] public section

/-! Five-label base. Bound each row separately using the singleton supports
of the other two. The finite tests only inspect individual subsets of five. -/
namespace FW.Five
open Finset Cells

def support (E : Family 5) : PointSet 5 := univ.filter fun i => {i} ∈ E
def len (E : Family 5) := (support E).card
def suffix (a : ℕ) : PointSet 5 := univ.filter fun i => 5 ≤ i.val+a

def allowed (a b c : ℕ) : Family 5 := univ.filter fun X =>
  X ⊆ suffix a ∧ ∀ i ∈ suffix b, ∀ j ∈ suffix c, (X ∪ {i} ∪ {j}).card ≤ 3

theorem final_segments : ∀ S : PointSet 5,
    (∀ i ∈ S, ∀ j : Fin 5, i < j → j ∈ S) → S = suffix S.card := by decide +kernel

theorem support_eq {E : Family 5} (hr : Right E) : support E = suffix (len E) := by
  apply final_segments
  intro i hi j hij
  have h := hr _ (mem_filter.mp hi).2 i (mem_singleton_self _) j hij (by simp [hij.ne'])
  simpa [support] using h

theorem five_tie : allowed 5 3 4 ⊆ ball (univ : PointSet 5) 1 := by decide +kernel

def upperMass (G : Family 5) : ℕ :=
  ∑ X ∈ G, up ((S-p)^X.card*(p+1)^(5-X.card)) (S^4)

theorem sum_val {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    val (∑ i ∈ s, f i) = ∑ i ∈ s, val (f i) := by
  unfold Cells.val
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv]

theorem mass_upper (G : Family 5) : mass Q G ≤ val (upperMass G) := by
  rw [upperMass,sum_val,mass_atom]
  apply sum_le_sum
  intro X _
  apply le_trans _ (ceil_val (by decide : 0 < 5))
  have hq : Q ≤ val (S-p) := by
    rw [show S-p=q+1 by decide]
    exact q_bracket.2
  apply le_trans (mul_le_mul (pow_le_pow_left₀ Q_pos.le hq X.card)
    (pow_le_pow_left₀ P_pos.le critical_bracket.2 (5-X.card)) (pow_nonneg P_pos.le _)
    (pow_nonneg (val_nn _) _))
  have h := card_finset_fin_le X
  unfold Cells.val
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le h]
  push_cast
  exact le_rfl

def scalar (x y z a b c d : ℕ) : Bool :=
  let t := exponent 5
  power x t a && power y t b && power z t c && power m t d &&
    a+1+(b+1)+(c+1) < 3*d

theorem strict {x y z a b c d : ℕ} (h : scalar x y z a b c d = true) :
    val x^e 5 + val y^e 5 + val z^e 5 < 3*(P^2)^e 5 := by
  simp only [scalar,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hz⟩,hd⟩,hs⟩ := h
  have he : 0 < (exponent 5).b := by decide
  have hu := upper_power he hx (val_nn _) le_rfl
  have hv := upper_power he hy (val_nn _) le_rfl
  have hw := upper_power he hz (val_nn _) le_rfl
  have hm := lower_power he hd m_bracket.1
  have hlt : Cells.val (a+1)+Cells.val (b+1)+Cells.val (c+1) < 3*Cells.val d := by
    unfold Cells.val
    rw [← add_div,← add_div,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast hs)
  unfold e
  linarith

theorem pair5 : scalar (w 5 0) (up (pair 5 5) 2) (up (pair 5 5) 2)
    49129552360691 183684105903486 183684105903486 140023522239918 = true := by decide +kernel

theorem pair4 : scalar (w 4 0) (up (pair 4 4) 2) (up (pair 4 4) 2)
    69656589049578 175202654016110 175202654016110 140023522239918 = true := by decide +kernel

theorem two : scalar (upperMass (allowed 2 2 2)) (upperMass (allowed 2 2 2)) (upperMass (allowed 5 2 2))
    98760118195257 98760118195257 214064515354097 140023522239918 = true := by decide +kernel

theorem three : scalar (upperMass (allowed 3 2 4)) (upperMass (allowed 3 2 4)) (upperMass (allowed 5 2 3))
    116168341733161 116168341733161 171448188985514 140023522239918 = true := by decide +kernel

theorem many : scalar (upperMass (allowed 2 2 2)) (upperMass (allowed 5 2 4)) (upperMass (allowed 5 2 4))
    98760118195257 149028261318441 149028261318441 140023522239918 = true := by decide +kernel

end FW.Five
