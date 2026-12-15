module

public import BollobasScott.RankFourFull.MixedNorm

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Mix
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}
variable (T : Finset E) (i₁ i₂ i₃ : E → ι) (w : E → ℝ)

/-- The mixed estimate specialized to one coefficient per unordered triple.
The cap on triple weights and the lower bound on the price are used only later. -/
theorem Fixed.mixedBound (h : Fixed u μ) {H b : ℝ} (mono : ∀ i s, 0 ≤ deriv i u s)
    (dist : ∀ e ∈ T, i₁ e ≠ i₂ e ∧ i₁ e ≠ i₃ e ∧ i₂ e ≠ i₃ e)
    (inj : Set.InjOn (fun e => ({i₁ e,i₂ e,i₃ e} : Finset ι)) ↑T)
    (hw : ∀ e ∈ T, 0 ≤ w e) (hh : 0 ≤ H) :
    MixedBound T i₁ i₂ i₃ w μ u H b := by
  let S := (active μ u b).disjSum T
  let A : ι ⊕ E → Finset ι := Sum.elim (fun i => {i}) (fun e => {i₁ e,i₂ e,i₃ e})
  let p : ι ⊕ E → ℝ := Sum.elim (fun _ => 0)
    (fun e => tripleBias μ u (i₁ e) (i₂ e) (i₃ e))
  let y : ι ⊕ E → ℝ := Sum.elim (fun _ => 8*H) (fun e => max 0 (w e))
  have hy : 0 ≤ y := by
    rintro (i|e)
    · exact mul_nonneg (by norm_num) hh
    · exact le_max_left _ _
  have yw (e) (he : e ∈ T) : y (.inr e) = w e := max_eq_right (hw e he)
  have three (e) (he : e ∈ T) : (A (.inr e)).card = 3 := by
    obtain ⟨ij,ik,jk⟩ := dist e he
    simp [A,ij,ik,jk]
  have d : Distinct S A := by
    rintro (i|e) he (j|f) hf eq
    · simpa [A] using eq
    · have c := three f (inr_mem_disjSum.mp hf)
      rw [← eq] at c
      simp [A] at c
    · have c := three e (inr_mem_disjSum.mp he)
      rw [eq] at c
      simp [A] at c
    · exact congrArg Sum.inr (inj (inr_mem_disjSum.mp he) (inr_mem_disjSum.mp hf) eq)
  have typ : ∀ e ∈ S, Allowed μ u (A e) (p e) := by
    rintro (i|e) he
    · exact Or.inl ⟨card_singleton i,rfl⟩
    refine Or.inr ⟨three e (inr_mem_disjSum.mp he),
      le_trans (FiniteSchedule.bounds _).2.2.1 (le_max_left _ _),?_⟩
    intro i hi
    simp only [A,Sum.elim_inr,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have est := mixed h mono hy d typ
  refine ⟨√(moment μ u)*N S y,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt h.pos.le,N_sq,normSq,sum_disjSum]
    apply le_of_eq
    congr 2
    exact sum_congr rfl fun e he => by rw [yw e he]
  · have mass_eq : mass S p y = ∑ e ∈ T, w e * tripleBias μ u (i₁ e) (i₂ e) (i₃ e) := by
      rw [mass,sum_disjSum]
      simp only [p,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add]
      exact sum_congr rfl fun e he => by rw [yw e he]
    rw [mass_eq,dot_poly,sum_disjSum] at est
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) est
    · refine sum_congr rfl fun i _ => ?_
      simp [A,y,cov,dot,chi,mul_comm]
    · refine sum_congr rfl fun e he => ?_
      obtain ⟨ij,ik,jk⟩ := dist e he
      rw [yw e he]
      simp [A,cubicCov,dot,chi,ij,ik,jk,mul_assoc,mul_comm]

/-- Shared witness payment with the moment obligation discharged. -/
theorem Fixed.pay_distinct_leaves (h : Fixed u μ) {H b W : ℝ}
    (mono : ∀ i s, 0 ≤ deriv i u s)
    (dist : ∀ e ∈ T, i₁ e ≠ i₂ e ∧ i₁ e ≠ i₃ e ∧ i₂ e ≠ i₃ e)
    (inj : Set.InjOn (fun e => ({i₁ e,i₂ e,i₃ e} : Finset ι)) ↑T)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 8*H)
    (hw : ∀ e ∈ T, 0 ≤ w e ∧ w e ≤ 2*H)
    (hh : 0 ≤ H) (hb : 16/5*moment μ u ≤ b)
    (save₁ : 295/1000*H ≤ W)
    (save₂ : (313/1000-2/5*(b-16/5*moment μ u))*H ≤ W)
    (save₃ : (16/25+8*(2*moment μ u/(16/25)-b))*H ≤ W) :
    leafBill T i₁ i₂ i₃ w μ u a b ≤ W :=
  h.pay_leaves T i₁ i₂ i₃ w dist a ha hw hh hb
    (h.mixedBound T i₁ i₂ i₃ w mono dist inj (fun e he => (hw e he).1) hh) save₁ save₂ save₃

end
end BollobasScott.RankFour.Full
