module

public import MCycles.Six.FiveFinal
public import MCycles.Six.Equality

@[expose] public section

/-! # Joint five- and six-cycle inequalities
The shift n + 4 in the square bound retains a multiple of the five-cycle deficit.
All comparisons below use signed arithmetic. -/

namespace SixGap
open Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V]

theorem exc_dev (T : Tournament V) : exc (sgn T) = dev (sgn T) := by
  have h := sgn_isSkew T
  linarith only [h.S4_exc, h.S4_dev]

set_option maxHeartbeats 1000000 in
/-- The two cycle counts on an arbitrary tournament, with denominators cleared. -/
theorem joint (T : Tournament V) (h9 : 9 ≤ ord V) :
    1920 * (T.cycleCount 6 : ℚ) +
      (2 * ord V - 13) * (ord V * (ord V - 1) * (ord V ^ 3 - 4 * ord V ^ 2 + ord V - 14)
        - 160 * (T.cycleCount 5 : ℚ)) ≤
    5 * ((ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3)
      - 4 * ord V * (ord V - 1) * (2 * ord V - 17)) := by
  have h := sgn_isSkew T
  have f := deficit T
  rw [exc_dev T] at f
  have s := mul_nonneg (show 0 ≤ 6 * ord V + 3 by linarith) (sg_nonneg (sgn T))
  have t := mul_nonneg (show 0 ≤ 2 * ord V - 13 by linarith) (tau_nonneg (sgn T))
  have e := congrArg (fun z : ℚ => (2 * ord V - 13) * z) h.S4_dev
  have g := congrArg (fun z : ℚ => (2 * ord V - 13) * z) f
  linarith only [e, g, s, t, six_gap T, h.norm_shift (ord V + 4), h.score_part h9]

/-- This form still applies at orders with no nearly doubly regular tournament. -/
theorem six_refined (T : Tournament V) (h4 : Fintype.card V % 4 = 1)
    (h9 : 9 ≤ Fintype.card V) :
    384 * (T.cycleCount 6 : ℚ) + 4 * ord V * (ord V - 1) * (2 * ord V - 17) ≤
      (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3) := by
  have n9 : 9 ≤ ord V := by unfold ord; exact_mod_cast h9
  have f := mul_nonneg (show 0 ≤ 2 * ord V - 13 by linarith) (deficit_nonneg T h4 h9).1
  linarith only [joint T n9, f]

theorem joint_comparison (T S : Tournament V) (hS : S.NearlyDoublyRegular)
    (h9 : 9 ≤ ord V) :
    96 * ((T.cycleCount 6 : ℚ) - S.cycleCount 6) +
      8 * (2 * ord V - 13) * ((S.cycleCount 5 : ℚ) - T.cycleCount 5) ≤
      ord V * (ord V - 1) * (3 * ord V - 8) := by
  obtain ⟨r, m⟩ := (nearlyDoublyRegular_iff S).mp hS
  have e := congrArg (fun z : ℚ => (2 * ord V - 13) * z) (deficit_eq_zero S r m)
  linarith only [joint T h9, ndr_deficit S hS, e]

theorem sharper_gap (T S : Tournament V) (hS : S.NearlyDoublyRegular)
    (h9 : 9 ≤ Fintype.card V) :
    96 * ((T.cycleCount 6 : ℚ) - S.cycleCount 6) ≤
      ord V * (ord V - 1) * (3 * ord V - 8) := by
  have n9 : 9 ≤ ord V := by unfold ord; exact_mod_cast h9
  have h : (T.cycleCount 5 : ℚ) ≤ S.cycleCount 5 := by
    exact_mod_cast (five_le T S hS rfl h9).1
  have f := mul_nonneg (show 0 ≤ 2 * ord V - 13 by linarith) (sub_nonneg.mpr h)
  linarith only [joint_comparison T S hS n9, f]

/-- Reproof of Savchenko's five-cycle bound in the range needed for the DR comparison. -/
theorem dr_five_bound (T : Tournament V) (h7 : 7 ≤ ord V) :
    160 * (T.cycleCount 5 : ℚ) ≤ ord V * (ord V - 1) *
      (ord V ^ 3 - 4 * ord V ^ 2 + ord V + 6) ∧
    (160 * (T.cycleCount 5 : ℚ) = ord V * (ord V - 1) *
      (ord V ^ 3 - 4 * ord V ^ 2 + ord V + 6) ↔ T.DoublyRegular) := by
  have f := deficit T
  rw [exc_dev T] at f
  have q := (sgn_isSkew T).tau_le
  have z := sg_nonneg (sgn T)
  have d := IsSkew.dev_nonneg (A := sgn T)
  have p := mul_nonneg (mul_nonneg (show 0 ≤ ord V by linarith)
    (show 0 ≤ ord V - 7 by linarith)) z
  refine ⟨by linarith only [f, q, z, d, p], ?_⟩
  rw [doublyRegular_iff_dev]
  constructor
  · intro e
    constructor <;> linarith only [f, q, z, d, p, e]
  · rintro ⟨s, v⟩
    rw [s, v] at f
    rw [s] at q
    linarith only [f, q, tau_nonneg (sgn T)]

theorem dr_five_le (T D : Tournament V) (hD : D.DoublyRegular) (h7 : 7 ≤ ord V) :
    T.cycleCount 5 ≤ D.cycleCount 5 ∧
      (T.cycleCount 5 = D.cycleCount 5 ↔ T.DoublyRegular) := by
  obtain ⟨a, b⟩ := dr_five_bound T h7
  have c := (dr_five_bound D h7).2.mpr hD
  rw [← c] at a b
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (T.cycleCount 5 : ℚ) ≤ D.cycleCount 5 by linarith)
  · rw [← b]
    constructor
    · intro h; rw [h]
    · intro h; exact_mod_cast (show (T.cycleCount 5 : ℚ) = D.cycleCount 5 by linarith)

end SixGap
