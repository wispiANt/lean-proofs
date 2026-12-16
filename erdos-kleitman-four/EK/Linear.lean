module

public import EK.SlopeCore
public import EK.LinearSwap
public import EK.Shift
public import EMC.MomentsCompare

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Linear
open EK.Slope EK.Finite Counting
variable {k : ℕ} {F : Family k} {i j : Point k} {β : ℝ}

def U (F : Family k) (X : Block k) := 1 - (E k : ℝ) * K k univ (ind F) X
def Ylin (F : Family k) (β : ℝ) (X : Block k) :=
  ind F X * U F X + (gamma k : ℝ) * β * T F X

lemma mono (hf : Shifted F) : ShiftMono k (ind F) := by
  intro i j hij A hA
  have hs := (mem_powersetCard.mp hA).1
  have hi : i ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
  have hj : j ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
  by_cases h : insert j A ∈ F
  · have a := hf _ h i j hij (mem_insert_self ..) (by simp [hi,hij.ne])
    rw [erase_insert hj] at a
    simp [ind,h,a]
  unfold ind
  split_ifs <;> norm_num
  contradiction

def cross (F : Family k) (β : ℝ) (s : Block k) (i j : Point k) (A : Block k) :=
  avg (layer (k-1) (s \ A)) (fun B =>
    ind F (insert i A) * ind F (insert j B) *
    ((gamma k : ℝ) * β * (2 * ((k:ℝ)/(3*k+1))) *
      avg (layer k ((s \ A) \ B)) (ind F) - 1))

lemma exchange (F : Family k) (β : ℝ) (s : Block k) (i j : Point k) :
    avg (layer (k-1) s) (cross F β s i j) =
    avg (layer (k-1) s) (cross F β s j i) := by
  unfold cross
  rw [avg_disj_comm]
  apply avg_congr
  intro A _
  apply avg_congr
  intro B _
  have e : (s \ A) \ B = (s \ B) \ A := by ext x; simp only [mem_sdiff]; tauto
  rw [e,mul_comm (ind F (insert j A))]

def weight (F : Family k) (β : ℝ) (s : Block k) :=
  1 - (((2:ℝ)*k+1)/k)*avg (layer k s) (ind F) +
    (gamma k : ℝ) * β * (((k:ℝ)+1)/(3*k+1)) * J F s

lemma weight_lower (hk : 1 ≤ k) (hb : (k:ℝ)/(k+1) ≤ β) (F : Family k)
    {s : Block k} (hs : s.card = 3*k) :
    ((k:ℝ)-1)/(3*k) ≤ weight F β s := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have g : (gamma k : ℝ) = (3*(k:ℝ)+1)/k * ((2*k+1)/k) := by
    unfold gamma E
    push_cast
    field_simp
    ring
  have hc : ((2:ℝ)*k+1)/k ≤ (gamma k : ℝ) * β * (((k:ℝ)+1)/(3*k+1)) := by
    rw [g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
    apply le_of_eq
    field_simp
  have hj : 0 ≤ J F s := by
    have hn (X : Block k) : 0 ≤ ind F X := by unfold ind; split <;> norm_num
    unfold J K avg
    exact div_nonneg (sum_nonneg fun X _ => mul_nonneg (hn X)
      (div_nonneg (sum_nonneg fun Z _ => hn Z) (by positivity))) (by positivity)
  have hl : avg (layer k s) (ind F) - 1/3 ≤ J F s := pair_lower hs F
  unfold weight
  have he : ((k:ℝ)-1)/(3*k) = 1 - ((2:ℝ)*k+1)/k * (1/3) := by field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc hj,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ ((2:ℝ)*k+1)/k by positivity)]

private lemma decomp (hk : 1 ≤ k) (F : Family k) (β : ℝ)
    (s A : Block k) (i j : Point k) (hj : j ∉ s \ A) (hs : (s \ A).card = 3*k)
    (hx : univ \ insert i A = insert j (s \ A)) :
    Ylin F β (insert i A) = ind F (insert i A) * weight F β (s \ A) +
      cross F β s i j A := by
  have e := swap_pair_insert hk _ j hj hs (ind F)
  simp only [avg_mul_left] at e
  have ee : (E k : ℝ) = (3*(k:ℝ)+1)/k := by unfold E; push_cast; rfl
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold Ylin U T weight cross J K
  rw [hx,e,avg_insert _ _ hj _ hk,hs,ee]
  have hr (a b c d : ℝ) : a*b*(c*d-1) = a*c*(b*d)-a*b := by ring
  simp only [hr, avg_sub, avg_mul_left]
  push_cast
  field_simp
  ring

lemma delta_bound (hk : 1 ≤ k) (hb : (k:ℝ)/(k+1) ≤ β)
    (hm : ShiftMono k (ind F)) (hij : i < j) :
    ((k:ℝ)-1)/(3*k) * EMC.delta k i j (ind F) ≤ EMC.delta k i j (Ylin F β) := by
  let s := univ \ {i,j}
  rw [EMC.delta,EMC.delta,← avg_mul_left]
  apply le_of_add_le_add_right (a := avg (layer (k-1) s) (cross F β s j i))
  conv_lhs => rhs; rw [exchange]
  rw [← avg_add, ← avg_add]
  apply avg_mono
  intro A ha
  have hs := swap_card (Fintype.card_fin _) hij ha
  obtain ⟨hx,hy⟩ := swap_sdiff hij ha
  rw [decomp hk F β s A i j (by simp [s]) hs hx,
    decomp hk F β s A j i (by simp [s]) hs hy]
  have h := mul_le_mul_of_nonneg_right (weight_lower hk hb F hs)
    (sub_nonneg.mpr (hm i j hij A ha))
  dsimp only [s]
  linarith only [h]

/-- Signed linear bound. The finite choice β = k/(k+1) and the large-rank
    choice β = 1 both satisfy the hypothesis. -/
theorem test (hk : 1 ≤ k) (hb : (k:ℝ)/(k+1) ≤ β) (hf : Shifted F) :
    ((k:ℝ)-1)/(3*k) * avg (layer k univ) (fun X => lin (coeff k (ind F)) X ^ 2) ≤
    avg (layer k univ) (fun X =>
      (ind F X * U F X + (gamma k : ℝ) * β * T F X) * lin (coeff k (ind F)) X) :=
  avg_Y_mul_lin_ge hk (by simp [Point]; omega) (mono hf)
    (fun _ _ hij => delta_bound hk hb (mono hf) hij)

end EK.Linear
