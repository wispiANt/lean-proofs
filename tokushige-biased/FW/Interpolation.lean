module

public import FW.Correction
public import FW.Schedule
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Power-mean transfer and interpolation at the last coordinate. -/
namespace FW
open Finset Cells
noncomputable section
abbrev Vector3 := Fin 3 → ℝ
def normPow (b x : ℝ) := (x/P^2)^b
def total (b : ℝ) (x : Vector3) := ∑ i, normPow b (x i)

variable {B b : ℝ} {x y : Vector3}

theorem norm_mono (hb : 0 ≤ b) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    normPow b s ≤ normPow b t :=
  Real.rpow_le_rpow (div_nonneg hs (sq_nonneg _)) (div_le_div_of_nonneg_right h (sq_nonneg _)) hb

theorem norm_strict (hb : 0 < b) {s t : ℝ} (hs : 0 ≤ s) (h : s < t) :
    normPow b s < normPow b t :=
  Real.rpow_lt_rpow (div_nonneg hs (sq_nonneg _))
    (div_lt_div_of_pos_right h (pow_pos P_pos _)) hb

theorem total_mono (hb : 0 ≤ b) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    total b x ≤ total b y :=
  sum_le_sum fun i _ => norm_mono hb (hx i) (h i)

theorem total_strict (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i)
    {j : Fin 3} (hj : x j < y j) : total b x < total b y :=
  sum_lt_sum (fun i _ => norm_mono hb.le (hx i) (h i))
    ⟨j,mem_univ _,norm_strict hb (hx j) hj⟩

theorem mean_transfer (hb : 0 < b) (hB : b ≤ B) (hx : ∀ i, 0 ≤ x i)
    (h : total B x ≤ 3) :
    total b x ≤ 3 ∧ (3 ≤ total b x → total B x = 3) := by
  have hc : 1 ≤ B/b := (one_le_div hb).mpr hB
  have ht (i) : 1+B/b*(normPow b (x i)-1) ≤ normPow B (x i) := by
    have h0 := div_nonneg (hx i) (sq_nonneg P)
    have hg := tangent_nn hc (Real.rpow_nonneg h0 b)
    unfold tangent at hg
    rw [← Real.rpow_mul h0,mul_div_cancel₀ _ hb.ne'] at hg
    unfold normPow
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at hs
  norm_num [total] at hs h ⊢
  constructor
  · by_contra! hh
    nlinarith
  intro hh
  nlinarith

def blend (x y : Vector3) (t : ℝ) : Vector3 := fun i => y i+t*(x i-y i)

theorem interpolate (hb : 0 < b) (h0 : total b y < 3) (h1 : 3 ≤ total b x)
    (h : ∀ i, y i < x i) :
    ∃ z : Vector3, total b z = 3 ∧ ∀ i, y i < z i ∧ z i ≤ x i := by
  have hc : Continuous fun t => total b (blend x y t) := by
    unfold total normPow blend
    apply continuous_finsetSum
    intro i _
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hb.le)
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (3:ℝ) ∈ Set.Icc (total b (blend x y 0)) (total b (blend x y 1)) by
      simpa [blend,total] using And.intro h0.le h1)
  have ht0 : 0 < t := ht.lt_of_ne (fun e => h0.ne (by simpa [← e,blend,total] using he))
  refine ⟨blend x y t,he,fun i => ?_⟩
  unfold blend
  constructor <;> nlinarith [h i]

theorem order_three (x : Vector3) : ∃ i j k, x j ≤ x i ∧ x k ≤ x j ∧
    ∀ f : Vector3, ∑ l, f l = f i+f j+f k := by
  have aux (i j k : Fin 3) (h : x j ≤ x i) (g : ∀ f : Vector3, ∑ l, f l = f i+f j+f k) :
      ∃ i j k, x j ≤ x i ∧ x k ≤ x j ∧ ∀ f : Vector3, ∑ l, f l = f i+f j+f k := by
    rcases le_total (x k) (x j) with h1|h1
    · exact ⟨i,j,k,h,h1,g⟩
    rcases le_total (x i) (x k) with h2|h2
    · exact ⟨k,i,j,h2,h,fun f => by rw [g f]; ring⟩
    exact ⟨i,k,j,h2,h1,fun f => by rw [g f]; ring⟩
  rcases le_total (x 0) (x 1) with h|h
  · exact aux 1 0 2 h (fun f => by rw [Fin.sum_univ_three]; ring)
  exact aux 0 1 2 h Fin.sum_univ_three

theorem Cells.Exponents.properties {B b : Exp} (h : Cells.Exponents B b) :
    0 < b.real ∧ b.real ≤ B.real ∧ B.real ≤ 1 := by
  have hb : 0 < b.real := div_pos (by exact_mod_cast h.bn) (by exact_mod_cast h.bd)
  have hh : ratio B b = B.real/b.real := by
    unfold ratio Exp.real
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  exact ⟨hb,(one_le_div hb).mp (hh ▸ h.ratio_ge),h.le⟩

end
end FW
