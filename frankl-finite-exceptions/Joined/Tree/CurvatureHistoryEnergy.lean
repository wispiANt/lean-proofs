module

public import Joined.FiniteHistoryCorrelation
public import Joined.FiniteHistoryLinearity
public import Joined.Tree.CurvatureDrift

@[expose] public section

open Finset WindowRanks
open scoped BigOperators

namespace WindowTree

/-- A bounded history-measurable potential can multiply a step
without changing the order of its conditional drift. -/
theorem curvature_history_pairing {Ω H : Type*} [Fintype Ω] [Fintype H]
    (F Δ : Ω → ℝ) (hist : Ω → H) (A : ℝ)
    (hF : ∀ x, |F x| ≤ A)
    (hMeas : ∀ x y, hist x = hist y → F x = F y) :
    |𝔼 x : Ω, F x*Δ x| ≤ A*(𝔼 x : Ω, |finiteHistoryAverage (fun _ => 1) Δ hist x|) := by
  classical
  let G (h : H) := if t : ∃ x, hist x = h then F t.choose else 0
  have hG (x : Ω) : G (hist x) = F x := by
    let t : ∃ y, hist y = hist x := ⟨x,rfl⟩
    unfold G
    rw [dif_pos t]
    exact hMeas _ _ t.choose_spec
  have H' := finite_history_pairing (fun _ => 1) Δ hist (fun _ => zero_le_one) G
  simp only [one_mul,hG] at H'
  have he : (𝔼 x : Ω, F x*Δ x) =
      𝔼 x : Ω, F x*finiteHistoryAverage (fun _ => 1) Δ hist x := by
    simp only [expect_eq_sum_div_card,H']
  rw [he]
  refine (abs_expect_le _ _).trans ?_
  rw [mul_expect]
  exact expect_le_expect fun x _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hF x) (abs_nonneg _)

/-- Two conditional drifts for the same adjacent step control its
mean square. The reverse history observes the terminal field and
the forward history observes the initial field. -/
theorem curvature_history_step_square {Ω H J : Type*} [Fintype Ω] [Fintype H] [Fintype J]
    (F G : Ω → ℝ) (p : Ω → H) (q : Ω → J) (A D E : ℝ) (hA : 0 ≤ A)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ A)
    (hp : ∀ x y, p x = p y → F x = F y) (hq : ∀ x y, q x = q y → G x = G y)
    (hpD : (𝔼 x : Ω, |finiteHistoryAverage (fun _ => 1) (fun y => G y-F y) p x|) ≤ D)
    (hqE : (𝔼 x : Ω, |finiteHistoryAverage (fun _ => 1) (fun y => F y-G y) q x|) ≤ E) :
    (𝔼 x : Ω, (G x-F x)^2) ≤ A*(D+E) := by
  have h₁ := (curvature_history_pairing F (fun y => G y-F y) p A hF hp).trans
    (mul_le_mul_of_nonneg_left hpD hA)
  have h₂ := (curvature_history_pairing G (fun y => F y-G y) q A hG hq).trans
    (mul_le_mul_of_nonneg_left hqE hA)
  have he : (𝔼 x : Ω, (G x-F x)^2) =
      -(𝔼 x : Ω, F x*(G x-F x))-(𝔼 x : Ω, G x*(F x-G x)) := by
    rw [← expect_neg_distrib,← expect_sub_distrib]
    exact expect_congr rfl fun _ _ => by ring
  rw [he,mul_add]
  linarith only [neg_le_abs (𝔼 x : Ω, F x*(G x-F x)),
    neg_le_abs (𝔼 x : Ω, G x*(F x-G x)),h₁,h₂]

end WindowTree

namespace WindowTree

open Classical in
theorem history_average_eq_expect {Ω H : Type*} [Fintype Ω]
    (F : Ω → ℝ) (hist : Ω → H) (x : Ω) :
    finiteHistoryAverage (fun _ => 1) F hist x =
      𝔼 y ∈ (univ.filter (fun y => hist y = hist x)), F y := by
  classical
  rw [finiteHistoryAverage,expect_eq_sum_div_card]
  simp

theorem history_avg_expect {Ω H : Type*} [Fintype Ω] [Fintype H]
    (F : Ω → ℝ) (hist : Ω → H) :
    (𝔼 x : Ω, finiteHistoryAverage (fun _ => 1) F hist x) = 𝔼 x : Ω, F x := by
  classical
  simp only [expect_eq_sum_div_card]
  congr 1
  simpa only [if_true,one_mul] using
    finite_history_average_integral (fun _ => 1) F hist (fun _ => zero_le_one) (fun _ => True)

/-- Average conditional drift of a smooth weight times a field.
The second moments in the mixed term are the unconditional moments
of the same adjacent step. -/
theorem curvature_history_product_drift {Ω H : Type*} [Fintype Ω] [Fintype H]
    (hist : Ω → H) (F x Δ ΔF : Ω → ℝ) (w w' : ℝ → ℝ)
    (A B L Q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hF : ∀ y, |F y| ≤ A) (hw : ∀ y, |w (x y)| ≤ B) (hw' : ∀ y, |w' (x y)| ≤ L)
    (hMeas : ∀ y z, hist y = hist z → F y = F z ∧ x y = x z)
    (hTaylor : ∀ y, |w (x y+Δ y)-w (x y)-w' (x y)*Δ y| ≤ Q*(Δ y)^2)
    (hLip : ∀ y, |w (x y+Δ y)-w (x y)| ≤ L*|Δ y|) :
    let E (H : Ω → ℝ) := 𝔼 y : Ω, |finiteHistoryAverage (fun _ => 1) H hist y|
    (E fun y => (F y+ΔF y)*w (x y+Δ y)-F y*w (x y)) ≤
      A*(L*E Δ+Q*(𝔼 y : Ω, (Δ y)^2))+B*E ΔF+
        L*(Real.sqrt (𝔼 y : Ω, (ΔF y)^2)*Real.sqrt (𝔼 y : Ω, (Δ y)^2)) := by
  classical
  intro E
  let J (y : Ω) := univ.filter (fun z => hist z = hist y)
  let D (y : Ω) := w (x y+Δ y)-w (x y)
  let Err (y : Ω) := D y-w' (x y)*Δ y
  have hstep (y : Ω) :
      (𝔼 z ∈ J y, ((F z+ΔF z)*w (x z+Δ z)-F z*w (x z))) =
        (F y*w' (x y))*(𝔼 z ∈ J y, Δ z)+F y*(𝔼 z ∈ J y, Err z)+
          w (x y)*(𝔼 z ∈ J y, ΔF z)+(𝔼 z ∈ J y, ΔF z*D z) := by
    simp only [mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun z hz => ?_
    obtain ⟨h₁,h₂⟩ := hMeas z y (mem_filter.mp hz).2
    simp only [Err,D,h₁,h₂]
    ring
  have hbound (y : Ω) :
      |𝔼 z ∈ J y, ((F z+ΔF z)*w (x z+Δ z)-F z*w (x z))| ≤
        (A*L) * |𝔼 z ∈ J y, Δ z|+(A*Q)*(𝔼 z ∈ J y, (Δ z)^2)+
          B * |𝔼 z ∈ J y, ΔF z|+L*(𝔼 z ∈ J y, |ΔF z| * |Δ z|) := by
    rw [hstep]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hF y) (hw' y) (abs_nonneg _) hA) (abs_nonneg _)
    · rw [abs_mul,mul_assoc,mul_expect]
      refine mul_le_mul (hF y) ((abs_expect_le _ _).trans (expect_le_expect fun z _ => ?_)) (abs_nonneg _) hA
      exact hTaylor z
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw y) (abs_nonneg _)
    · refine (abs_expect_le _ _).trans ?_
      rw [mul_expect]
      refine expect_le_expect fun z _ => ?_
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hLip z) (abs_nonneg _)
  have hmix : (𝔼 y : Ω, |ΔF y| * |Δ y|) ≤
      Real.sqrt (𝔼 y : Ω, (ΔF y)^2)*Real.sqrt (𝔼 y : Ω, (Δ y)^2) := by
    have h := expect_mul_sq_le_sq_mul_sq univ (fun y : Ω => |ΔF y|) (fun y => |Δ y|)
    simp only [sq_abs] at h
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact h
  simp only [E,history_average_eq_expect]
  refine (expect_le_expect fun y _ => hbound y).trans ?_
  simp only [expect_add_distrib,← mul_expect,J,← history_average_eq_expect]
  rw [history_avg_expect (fun z => (Δ z)^2) hist,
    history_avg_expect (fun z => |ΔF z| * |Δ z|) hist,mul_add,mul_assoc A L,mul_assoc A Q]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hmix hL) _

end WindowTree
