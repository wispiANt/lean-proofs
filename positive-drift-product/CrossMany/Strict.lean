module
public import CrossMany.GainLoss
@[expose] public section
noncomputable section
open Finset Real
namespace CrossMany
namespace Atom
variable {m : ℕ} {Y : EF.PointSet m} {β l : ℝ} {D : EF.PointSet m → ℤ}

theorem plus_nn (b0 : 0 ≤ β) (b1 : β ≤ 1) : 0 ≤ plus Y β l D :=
  sum_nonneg fun X _ => mul_nonneg (Heights.mass_nn b0 b1 Y X) (le_max_right _ _)

theorem minus_nn (b0 : 0 ≤ β) (b1 : β ≤ 1) : 0 ≤ minus Y β l D :=
  sum_nonneg fun X _ => mul_nonneg (Heights.mass_nn b0 b1 Y X) (le_max_right _ _)

theorem plus_minus (Y : EF.PointSet m) (β l : ℝ) (D : EF.PointSet m → ℤ) :
    Heights.moment Y β l D = 1+plus Y β l D-minus Y β l D := by
  have e : plus Y β l D-minus Y β l D = Heights.moment Y β l D-1 := by
    rw [plus,minus,← Heights.avg_sub]
    have f (x : ℝ) : max (x-1) 0-max (1-x) 0 = x-1 := by
      simp only [max_def]; split_ifs <;> linarith
    simp_rw [f]
    rw [Heights.avg_sub _ _ _ (fun _ => 1),Heights.avg_const]
    rfl
  linarith

theorem plus_add (Y : EF.PointSet m) (β l : ℝ) (D : EF.PointSet m → ℤ) :
    Heights.deviation Y β l D = plus Y β l D+minus Y β l D := by
  unfold Heights.deviation plus minus Heights.avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  rw [← mul_add]
  congr 1
  simp only [max_def,abs_eq_max_neg]
  split_ifs <;> linarith
end Atom

namespace Closing
variable {r : ℕ} {U V : Fin r → ℝ} {E H : ℝ}

theorem row_bound (u : ∀ i, 0 ≤ U i) (v : ∀ i, 0 ≤ V i)
    (ep : 0 < E) (es : E ≤ 1/100) (loss : ∑ i, V i ≤ 2*E)
    (weak : ∑ i, log (1+U i-V i) ≤ 0) (i : Fin r) :
    U i+V i ≤ 12*E := by
  have l (j) : V j ≤ 2*E := (single_le_sum (f := V) (fun x _ => v x) (mem_univ j)).trans loss
  have nn (j) : 0 ≤ log (1+U j-V j)+2*V j := by
    have t := Prefix.log_lower (show -(1/2) ≤ -V j by linarith [l j])
    have y := log_le_log (by linarith [l j] : 0 < 1+ -V j)
      (by linarith [u j] : 1+ -V j ≤ 1+U j-V j)
    nlinarith [l j,v j]
  have y := single_le_sum (fun j _ => nn j) (mem_univ i)
  rw [sum_add_distrib,← mul_sum] at y
  have f : 0 < 1+U i-V i := by linarith [u i,l i]
  have g := log_le_sub_one_of_pos (inv_pos.mpr f)
  rw [log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ f] at g
  have a : (1-4*E)*(1+U i-V i) ≤ 1 := by
    apply le_trans _ g
    apply mul_le_mul_of_nonneg_right _ f.le
    linarith [v i]
  have b : 1+U i-V i ≤ 1+8*E := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-4*E)
    nlinarith
  linarith [l i]

theorem strict_sum (u : ∀ i, 0 ≤ U i) (v : ∀ i, 0 ≤ V i) (ep : 0 < E)
    (es : E ≤ 1/100) (small : ∀ i, U i+V i ≤ 12*E)
    (strict : ∑ i, log (1+U i-V i) ≤ -((∑ i, (U i+V i))/H^2)) :
    (∑ i, U i)-(∑ i, V i) ≤ (24*E-1/H^2)*((∑ i, U i)+(∑ i, V i)) := by
  have q (i) : (U i-V i)-24*E*(U i+V i) ≤ log (1+U i-V i) := by
    rw [add_sub_assoc]
    apply le_trans _ (Prefix.log_lower (by linarith [u i,small i] : -(1/2) ≤ U i-V i))
    nlinarith [u i,v i,small i,mul_nonneg (u i) (v i)]
  have g := (sum_le_sum (s := univ) (fun i _ => q i)).trans strict
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_add_distrib] at g
  rw [sub_mul,one_div,mul_comm (H^2)⁻¹,← div_eq_mul_inv]
  linarith

theorem impossible {G L P Q e d : ℝ} (ep : 0 < E) (eq : E = G+L) (comp : L ≤ G)
    (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (e0 : 0 ≤ e) (es : e ≤ 1/100)
    (ga : G ≤ (1+e)*P+2*(E*e)) (lo : (1-e)*Q ≤ L+E*e)
    (str : P-Q ≤ (24*E-d)*(P+Q)) (gap : 24*E+20*e < d) : False := by
  have g : E ≤ 3*P := by nlinarith
  have x : P-Q < -(20*e)*(P+Q) := by
    apply str.trans_lt
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right g e0,mul_nonneg p0 e0,mul_nonneg q0 e0]
end Closing
end CrossMany
