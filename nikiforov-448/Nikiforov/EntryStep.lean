module

public import Nikiforov.Taylor
public import Nikiforov.Graph

@[expose] public section
noncomputable section
open Matrix SimpleGraph Finset
open scoped Classical
namespace Nikiforov.Completion
variable {n : ℕ} {q ρ : ℝ}

/-- A secant on the exponential factor suffices in place of differentiating
the prefactor at q = 1. -/
theorem prefactor (hq : 0 < q) (hu : q < 1) (hr : 0 < ρ) :
    (1+q)/2 * (ρ/Real.sqrt 2)^q ≤ ρ^q * (61/100 + q/10) := by
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have h₃ : 1/Real.sqrt 2 ≤ (7072:ℝ)/10000 := by
    rw [div_le_iff₀ h₂]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h := (convexOn_rpow_left (show 0 < 1/Real.sqrt 2 by positivity)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (sub_nonneg.mpr hu.le) hq.le (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.rpow_zero, Real.rpow_one] at h
  have hb : (1+q)/2 * (1/Real.sqrt 2)^q ≤ 61/100 + q/10 := by
    have hh := h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₃ hq.le))
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+q)/2)).trans ?_
    nlinarith [sq_nonneg (183*q-158.5)]
  rw [show ρ/Real.sqrt 2 = ρ*(1/Real.sqrt 2) by ring,
    Real.mul_rpow hr.le (by positivity), mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def Entry (T : SimpleGraph (Fin n)) (q ρ : ℝ) :=
  ∀ i j, T.Adj i j →
    ρ^q * (61/100+q/10) * (1-q/2+q/(2*ρ^2)*((T.adjMatrix ℝ)^3) i j) <
      lift (T.isHermitian_adjMatrix ℝ) (g q) i j

theorem adj_nonneg (T : SimpleGraph (Fin n)) (i j : Fin n) : 0 ≤ T.adjMatrix ℝ i j := by
  rw [adjMatrix_apply]; split <;> simp

theorem cube_nonneg (T : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ ((T.adjMatrix ℝ)^3) i j := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg
    (sum_nonneg fun l _ => mul_nonneg (adj_nonneg T i l) (adj_nonneg T l k)) (adj_nonneg T k j)

theorem strict_of_entry {G T : SimpleGraph (Fin n)} (hle : G < T)
    (hq : 0 < q) (hu : q < 1) (hr : 0 < ρ) (he : Entry T q ρ) :
    energy (2+q) G < energy (2+q) T := by
  let A := G.adjMatrix ℝ
  let B := T.adjMatrix ℝ
  let D := B-A
  let F := lift (T.isHermitian_adjMatrix ℝ) (g q)
  let C := (1+q)/2 * (ρ/Real.sqrt 2)^q
  have hcomp (i j : Fin n) : A i j ≤ B i j := by
    by_cases h : G.Adj i j
    · simp [A,B,adjMatrix_apply,h,hle.le h]
    simpa [A,B,adjMatrix_apply,h] using adj_nonneg T i j
  have ht := low_taylor (T.isHermitian_adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)
    (adj_nonneg G) hcomp hq hu hr
  have hD (i j : Fin n) : D i j = if T.Adj i j ∧ ¬ G.Adj i j then 1 else 0 := by
    by_cases h : G.Adj i j
    · simp [D,A,B,adjMatrix_apply,h,hle.le h]
    simp [D,A,B,adjMatrix_apply,h]
  have hentry (i j : Fin n) (h : T.Adj i j) :
      C * (1-q/2+q/(2*ρ^2)*(B^3) i j) < F i j := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (prefactor hq hu hr) ?_) (he i j h)
    exact add_nonneg (by linarith) (mul_nonneg (by positivity) (cube_nonneg T i j))
  have hmiss : ∃ i j, T.Adj i j ∧ ¬ G.Adj i j := by
    by_contra! h
    exact hle.not_ge fun i j e => h i j e
  have hsum : C * ((1-q/2)*trace (D^2) + q/(2*ρ^2)*trace (B^3*D)) < trace (F*D) := by
    rw [pow_two]
    simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,← sum_add_distrib]
    have pt (i j : Fin n) :
        C*((1-q/2)*(D i j*D j i)+q/(2*ρ^2)*((B^3) i j * D j i)) ≤ F i j*D j i := by
      by_cases h : T.Adj j i ∧ ¬ G.Adj j i
      · have h' : T.Adj i j ∧ ¬ G.Adj i j := ⟨h.1.symm, fun e => h.2 e.symm⟩
        simpa [hD, h, h'] using (hentry i j h'.1).le
      simp [hD,h]
    obtain ⟨i,j,h⟩ := hmiss
    refine sum_lt_sum (fun k _ => sum_le_sum fun l _ => pt k l)
      ⟨i,mem_univ _,sum_lt_sum (fun l _ => pt i l) ⟨j,mem_univ _,?_⟩⟩
    have h' : T.Adj j i ∧ ¬ G.Adj j i := ⟨h.1.symm, fun e => h.2 e.symm⟩
    simpa [hD,h,h'] using hentry i j h.1
  have hneg : (energy (2+q) G - energy (2+q) T)/(2+q) < 0 :=
    lt_of_le_of_lt ht (show -trace (F*D) + C * ((1-q/2)*trace (D^2) + q/(2*ρ^2)*trace (B^3*D)) < 0 by linarith only [hsum])
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2+q), zero_mul] at hneg
  exact sub_neg.mp hneg

end Nikiforov.Completion
