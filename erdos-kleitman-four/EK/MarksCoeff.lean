module

public import EK.Marks
public import EK.Shift
public import EMC.MomentsCompare

@[expose] public section


/-! Coefficient bounds for the first two marks. The one-mark count is the
general-density version of EMC.Marked.coeff_cap. -/
open Finset EMC EMC.Marked
noncomputable section
namespace EK.Marks
variable {k : ℕ} {F : Family k} {i j : Point k}

theorem shiftMono (hs : EK.Shifted F) : ShiftMono k (ind F) := by
  intro i j hij A hA
  obtain ⟨hi,hj⟩ := UniformEMC.subset_pair_compl.mp (mem_powersetCard.mp hA).1
  by_cases h : insert j A ∈ F
  · have ht : insert i A ∈ F := by
      simpa [erase_insert hj] using hs _ h i j hij (mem_insert_self _ _)
        (by simp [hij.ne,hi])
    simp [ind,h,ht]
  exact (show ind F (insert j A) = 0 by simp [ind,h]).le.trans (ind_nn _ _)

theorem coeff_cap (hk : 4 ≤ k) (F : Family k) (hij : i ≠ j) :
    coeff k (ind F) i ≤ capP F - avg (layer (k-1) (ground i j)) (miss F i) := by
  have hk₀ : 0 < k := by omega
  have hn₀ : k < Fintype.card (Point k) := by rw [Fintype.card_fin]; omega
  have h₀ : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      ≤ avg (layer k univ) (fun X => (if i ∈ X then 1 else 0) -
        ind F X * (if i ∈ X then 1 else 0)) := by
    apply avg_mono
    intro X hX
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases h : X ∈ F <;> simp [hi, hj, ind, h]
  have hmark : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      = kap (Fintype.card (Point k)) k * avg (layer (k-1) (ground i j)) (miss F i) := by
    have hc : ((layer (k-1) (ground i j)).card : ℝ) ≠ 0 := by
      rw [layer, card_powersetCard, ground_card hij]
      exact_mod_cast Nat.choose_ne_zero (show k-1 ≤ 4*k+1-2 by omega)
    rw [avg, sum_one_mark hk₀ (fun X => 1 - ind F X) hij, avg, ← one_mark_card_ratio hk₀ hn₀ hij]
    change _ = (↑(layer (k-1) (ground i j)).card : ℝ) / _ * _
    rw [div_mul_div_comm, mul_comm (↑(layer k (univ : Finset (Point k))).card : ℝ),
      mul_div_mul_left _ _ hc]
    rfl
  rw [hmark, avg_sub, avg_coord hn₀.le, avg_mul_coord hk₀ hn₀, ← density_avg] at h₀
  have hp := kap_pos_nat hk₀ hn₀
  have he : (k : ℝ) / Fintype.card (Point k)*(1-density F k) =
      kap (Fintype.card (Point k)) k * capP F := by
    rw [Fintype.card_fin,kap,capP]
    push_cast
    rw [add_sub_cancel_right,show (4*(k:ℝ)+1-k) = 3*k+1 by ring]
    have : (0:ℝ) < k := by exact_mod_cast hk₀
    field_simp
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀, he]

theorem diff (hs : EK.Shifted F) (hij : i < j) :
    x F i j = (avg (layer (k-1) (ground i j)) (miss F j) -
      avg (layer (k-1) (ground i j)) (miss F i))/4 := by
  have he (X) (hX : X ∈ layer (k-1) (ground i j)) :
      R F i j X*(1-R F i j X) = (1/4)*(miss F j X-miss F i X) := by
    have h := shiftMono hs i j hij X hX
    unfold R miss ind
    unfold ind at h
    split_ifs at * <;> norm_num at *
  rw [x,avg_congr he,avg_mul_left,avg_sub]
  ring

theorem pair_coeff (hk : 4 ≤ k) (hs : EK.Shifted F) (hij : i < j) :
    coeff k (ind F) i ≤ capP F - r F i j + 2*x F i j ∧
    coeff k (ind F) j ≤ capP F - r F i j - 2*x F i j := by
  have a := coeff_cap hk F hij.ne
  have b := coeff_cap hk F hij.ne.symm
  rw [show ground j i = ground i j by unfold ground; rw [pair_comm]] at b
  rw [r,mean_R,diff hs hij]
  constructor <;> linarith only [a,b]

theorem coeffs_of_bound (hk : 4 ≤ k) (hs : EK.Shifted F)
    (hi : i.val = 0) (hj : j.val = 1) {G : ℝ}
    (ha' : (Finite.A k:ℝ) ≤ density F k)
    (h : capP F - r F i j + 3/5*x F i j ≤ G) :
    let c := coeff k (ind F)
    let Z := G - 13/5*x F i j
    0 ≤ c i ∧ c i ≤ 3*k/(4*(k:ℝ)+1) ∧ c i ≤ Z+4*x F i j ∧
    (∀ a, a ≠ i → c a ≤ Z) ∧ 0 ≤ x F i j ∧ x F i j ≤ 1/4 := by
  intro c Z
  have hij : i < j := by rw [Fin.lt_def,hi,hj]; decide
  obtain ⟨h1,h2⟩ := pair_coeff hk hs hij
  have hm : Antitone c := coeff_antitone (by omega : 0 < k)
    (by rw [Fintype.card_fin]; omega) (shiftMono hs)
  have hx := (x_bounds F i j).1
  have mx : x F i j ≤ 1/4 := by
    have hn : (layer (k-1) (ground i j)).Nonempty := by
      apply powersetCard_nonempty.mpr
      rw [ground_card hij.ne]; omega
    refine le_trans ?_ (avg_const hn _).le
    apply avg_mono
    intro X _
    nlinarith [sq_nonneg (R F i j X-1/2)]
  refine ⟨?_,?_,?_,?_,hx,mx⟩
  · have hsum := sum_le_sum (s:=univ) (f:=c) (g:=fun _ => c i) (fun a _ => hm (by rw [Fin.le_def,hi]; omega : i ≤ a))
    rw [show ∑ a, c a = 0 from sum_coeff _ _, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact nonneg_of_mul_nonneg_right hsum (by positivity)
  · have hm0 : 0 ≤ avg (layer (k-1) (ground i j)) (miss F i) := by
      rw [avg,sum_miss]; positivity
    refine (coeff_cap hk F hij.ne).trans ((sub_le_self _ hm0).trans ?_)
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left ha' 1)
      (show 0 ≤ 4*(k:ℝ)/(3*k+1) by positivity)).trans ?_
    unfold Finite.A Finite.n
    push_cast
    field_simp
    exact le_of_eq (by ring)
  · unfold Z c
    linarith only [h,h1]
  · intro a hn
    refine le_trans (hm (by rw [Fin.le_def,hj]; have := mt Fin.ext hn; omega : j ≤ a)) ?_
    unfold Z c
    linarith only [h,h2]

theorem coeffs_finite (hk : 4 ≤ k) (hz : k ≤ 63) (hf : NoFour F) (hs : EK.Shifted F)
    (hi : i.val = 0) (hj : j.val = 1) (y : Rat)
    (ha : (Finite.A k:ℝ) + (Finite.delta k y:ℝ)*density (univ \ F) (k+1) ≤ density F k)
    (ho : 0 < outside F i j) :
    let c := coeff k (ind F)
    let Z := (Finite.g k y:ℝ) - 13/5*x F i j
    0 ≤ c i ∧ c i ≤ 3*k/(4*(k:ℝ)+1) ∧ c i ≤ Z+4*x F i j ∧
    (∀ a, a ≠ i → c a ≤ Z) ∧ 0 ≤ x F i j ∧ x F i j ≤ 1/4 := by
  have hij : i < j := by rw [Fin.lt_def,hi,hj]; decide
  have hd := (coeffs k hk hz y).2.2.2.2.2.2.1
  have ha' := le_trans (le_add_of_nonneg_right (mul_nonneg hd.le (density_nonneg _ _))) ha
  exact coeffs_of_bound hk hs hi hj ha' (marked hk hz hf hij.ne y ha ho)

end EK.Marks
