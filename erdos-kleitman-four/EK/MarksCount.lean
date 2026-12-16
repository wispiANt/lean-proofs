module

public import EK.MarksConstants
public import EK.MarksSpectral
public import EK.Size

@[expose] public section


open Finset EMC EMC.Marked UniformEMC EK.Finite EK.Finite.Mark
noncomputable section
namespace EK.Marks
variable {k : ℕ} {F : Family k} {i j : Point k}

def w (k a : ℕ) : ℝ := (4*k+1-2).choose a

theorem wp (hk : 4 ≤ k) {a : ℕ} (ha : a ≤ k+1) : 0 < w k a := by
  unfold w
  exact_mod_cast Nat.choose_pos (show a ≤ 4*k+1-2 by omega)

theorem w_eq (hk : 4 ≤ k) : w k k = P k * Size.w k k := by
  have h := Size.middle (show 3 ≤ k by omega)
  rw [Nat.cast_sub (Nat.choose_le_choose k (by omega))] at h
  unfold P A n
  push_cast
  unfold Size.w at *
  unfold w
  linarith

theorem w_prev (hk : 4 ≤ k) : w k k = 3*w k (k-1) := by
  have h := Nat.choose_succ_right_eq (4*k+1-2) (k-1)
  rw [Nat.sub_add_cancel (by omega), show 4*k+1-2-(k-1) = 3*k by omega] at h
  have e : (4*k+1-2).choose k = 3 * (4*k+1-2).choose (k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    rw [h]
    ring
  unfold w
  exact_mod_cast e

theorem w_next (hk : 4 ≤ k) :
    w k (k+1) * (3*k+1) = w k k * (3*k-1) * ((3*k+1)/(k+1)) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (4*k+1-2) k)
  rw [show 4*k+1-2-k = 3*k-1 by omega,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ 3*k),Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold w
  rw [← h]
  field_simp

private theorem count_miss (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    avg (layer (k-1) (ground i j)) (miss F i) * w k (k-1) =
    ((missing (F.filter (fun X => X.card = k)) k i j).card : ℝ) := by
  have he : missing (F.filter (fun X => X.card = k)) k i j = missing F k i j := by
    ext X
    rw [mem_missing,mem_missing]
    by_cases hh : (i ∉ X ∧ j ∉ X) ∧ X.card = k-1
    · simp [hh.1.1,hh.1.2,hh.2,card_insert_of_notMem, Nat.sub_add_cancel (show 1 ≤ k by omega)]
    simp only [mem_filter]
    tauto
  rw [avg,sum_miss,he,layer,card_powersetCard,ground_card hij]
  exact div_mul_cancel₀ _ (wp hk (by omega : k-1 ≤ k+1)).ne'

private theorem count_outside (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    outside F i j * w k k = ((dPart (F.filter (fun X => X.card = k)) i j).card : ℝ) := by
  have he : (∑ X ∈ layer k (ground i j), ind F X) =
      ∑ X ∈ layer k (ground i j), ind (F.filter (fun X => X.card = k)) X := by
    apply sum_congr rfl
    intro X hX
    simp [ind,(mem_powersetCard.mp hX).2]
  rw [outside,avg,he, sum_outside (fun X h => (mem_filter.mp h).2),
    layer,card_powersetCard,ground_card hij]
  exact div_mul_cancel₀ _ (wp hk (by omega : k ≤ k+1)).ne'

theorem count (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    density F k - (A k:ℝ) + 2/3*r F i j*P k ≤ outside F i j * P k := by
  let G := F.filter (fun X => X.card = k)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (card_bookkeeping (show 1 ≤ k by omega)
    (F:=G) (fun X h => (mem_filter.mp h).2) hij)
  simp only [Nat.cast_add] at hb
  have hj := count_miss hk F hij.symm
  rw [show ground j i = ground i j by unfold ground; rw [pair_comm]] at hj
  change (G.card:ℝ) + w k k + _ ≤ Size.w k k + _ at hb
  unfold G at hb
  rw [← count_miss hk F hij,← hj,← count_outside hk F hij,← density_mul F (by omega : k ≤ 4*k+1)] at hb
  have hw : 3*w k (k-1) = P k*Size.w k k := (w_prev hk).symm.trans (w_eq hk)
  rw [w_eq hk] at hb
  apply le_of_mul_le_mul_right _ (Size.pos (by omega : k ≤ 4*k+1))
  rw [r,mean_R]
  have hi' := congrArg (fun z => avg (layer (k-1) (ground i j)) (miss F i) * z) hw
  have hj' := congrArg (fun z => avg (layer (k-1) (ground i j)) (miss F j) * z) hw
  unfold P at *
  linarith only [hi',hj',hb]

theorem count_high (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    high F i j * P k * (3*k-1) ≤ density (univ \ F) (k+1) * (3*k+1) := by
  have he : high F i j * w k (k+1) ≤ density (univ \ F) (k+1) * Size.w k (k+1) := by
    rw [density_mul _ (by omega),high,avg,layer,card_powersetCard,ground_card hij,
      show (((4*k+1-2).choose (k+1)):ℝ) = w k (k+1) from rfl,
      div_mul_cancel₀ _ (wp hk le_rfl).ne']
    unfold ind
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show (powersetCard (k+1) (ground i j)).filter (· ∈ univ \ F) ⊆
      (univ \ F).filter (fun X => X.card = k+1) from fun X h =>
        mem_filter.mpr ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (mem_filter.mp h).1).2⟩)
  have hn := w_next hk
  rw [w_eq hk] at hn
  rw [Size.next] at he
  apply le_of_mul_le_mul_right _ (show 0 < (3*(k:ℝ)+1)/(k+1)*Size.w k k by
    have := Size.pos (k:=k) (j:=k) (by omega); positivity)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 3*(k:ℝ)+1 by positivity),
    congrArg (fun z => high F i j*z) hn]

end EK.Marks
