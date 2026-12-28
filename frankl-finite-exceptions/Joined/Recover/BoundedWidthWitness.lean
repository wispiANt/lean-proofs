module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Joined.Recover.Classes

@[expose] public section

open Finset

namespace Window.Recover

/-- Witness excess at a cut, in the prefix convention of §7. -/
noncomputable def witnessExcess (a : Parameters) (X : Fin a.r → Row a.n) (v : ℕ) : ℝ :=
  (a.t : ℝ) + (∑ i, (prefixCount v (X i) : ℝ)) - v

theorem witnessExcess_step (a : Parameters) (X : Fin a.r → Row a.n)
    {j v : ℕ} (hjv : j ≤ v) :
    witnessExcess a X j - ((v : ℝ)-j) ≤ witnessExcess a X v := by
  have hmono (i : Fin a.r) : prefixCount j (X i) ≤ prefixCount v (X i) := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_initialSegment.mpr ((mem_initialSegment.mp (mem_inter.mp hx).2).trans_le hjv)⟩
  have hsum : (∑ i, (prefixCount j (X i) : ℝ)) ≤ ∑ i, (prefixCount v (X i) : ℝ) :=
    sum_le_sum fun i _ => by exact_mod_cast hmono i
  unfold witnessExcess
  linarith only [hsum]

/-- The deterministic obstruction in Proposition 7.1. The two end grids
supply preceding cuts, and zero-sum coupling supplies the middle inequality. -/
theorem bounded_width_witness_obstruction (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D)
    {L R : ℕ} {gap H₀ H₁ : ℝ} (hH : H₀ < H₁) (hr : 0 < a.r)
    (hLeft : ∀ v ≤ L, ∃ j ≤ v, (v : ℝ)-j ≤ gap ∧ gap < witnessExcess a X j)
    (hRight : ∀ v, R ≤ v → v ≤ a.n →
      ∃ j ≤ v, (v : ℝ)-j ≤ gap ∧ gap < witnessExcess a X j)
    (hL : (a.r : ℝ)*H₁ < witnessExcess a X L)
    (hR : (a.r : ℝ)*H₁ < witnessExcess a X R)
    (hMiddle : ∀ v, L ≤ v → v ≤ R → ∃ q ∈ Set.Icc (0 : ℝ) 1,
      (1-q)*witnessExcess a X L+q*witnessExcess a X R-(a.r : ℝ)*H₀ ≤
        witnessExcess a X v) : False := by
  obtain ⟨v,hvn,hv⟩ := prefix_witness a D hShift hAdm X hX
  have hV : witnessExcess a X v ≤ 0 := by
    apply sub_nonpos.mpr
    exact_mod_cast hv
  have hEnd (j : ℕ) (hj : j ≤ v) (hg : (v : ℝ)-j ≤ gap)
      (he : gap < witnessExcess a X j) : False := by
    linarith only [hV, witnessExcess_step a X hj, hg, he]
  by_cases hvl : v ≤ L
  · obtain ⟨j,hj,hg,he⟩ := hLeft v hvl
    exact hEnd j hj hg he
  by_cases hrv : R ≤ v
  · obtain ⟨j,hj,hg,he⟩ := hRight v hrv hvn
    exact hEnd j hj hg he
  obtain ⟨q,hq,hM⟩ := hMiddle v (by omega) (by omega)
  have hp : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hm := mul_lt_mul_of_pos_left hH hp
  have h1 := mul_le_mul_of_nonneg_left hL.le (sub_nonneg.mpr hq.2)
  have h2 := mul_le_mul_of_nonneg_left hR.le hq.1
  linarith only [hV,hM,hm,h1,h2]

/-- The last-grid weights cost at most the error term in (7.1). -/
theorem bounded_width_terminal_price {length left right P : ℝ}
    (hLength : 0 < length) (hP : 0 ≤ P)
    (hMarks : length*(left^2+right^2) ≤ P^2) :
    left+right ≤ Real.sqrt (2/length)*P := by
  have hsq : (left+right)^2 ≤ (Real.sqrt (2/length)*P)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul_of_nonneg_right (show (left+right)^2 ≤ 2*(left^2+right^2) by
      nlinarith only [sq_nonneg (left-right)]) hLength.le
    have h := mul_le_mul_of_nonneg_left hMarks (by norm_num : (0 : ℝ) ≤ 2)
    apply le_of_mul_le_mul_right _ hLength
    have he : 2/length*P^2*length = 2*P^2 := by field_simp [hLength.ne']
    rw [he]
    linarith only [hm,h]
  exact le_of_sq_le_sq hsq (by positivity)

end Window.Recover
