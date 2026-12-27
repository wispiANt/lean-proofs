module

public import Recht.Basic
public import Recht.Scalar

@[expose] public section

open Matrix Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {M : Mat m K} {r : ℝ}

/-- Evaluate a real polynomial in one Hermitian matrix. -/
local macro "eval_cfc" : tactic => `(tactic|
  (repeat' first
    | rw [cfc_const ..]
    | rw [cfc_id' ..]
    | rw [cfc_add ..]
    | rw [cfc_sub ..]
    | rw [cfc_mul ..]
    | rw [cfc_pow ..])
  )

lemma P_eval (h : IsSelfAdjoint M) (r : ℝ) :
    cfc (P r) M =
      (1-2*r) • (M*M*M) - (2*r-3*r^2) • (M*M) + (r^2*(1-r)) • M +
      r • ((M*M)*((1-3*r^2) • (1 : Mat m K) - (2*(1-2*r)) • M)) +
      ((1-2*r)^2/beta r) • ((1-M)*(M-r • (M*M))*(1-M)) := by
  unfold P
  eval_cfc
  simp only [Algebra.algebraMap_eq_smul_one,pow_succ,pow_zero,
    mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  module

lemma N_eval (h : IsSelfAdjoint M) (r : ℝ) :
    cfc (N r) M =
      L r • (M*M*M) - (2/5*(1-2*r)-1/25) • (M*M) + (1/25*(1-r)) • M +
      (1/(16*(r+1/5))) • (M * (C r • (1 : Mat m K) - (2*L r) • M)^2) := by
  have e : N r = fun s => L r*s^3-(2/5*(1-2*r)-1/25)*s^2+1/25*(1-r)*s+
      (1/(16*(r+1/5)))*(s*(C r-2*L r*s)^2) := by funext s; unfold N; ring
  rw [e]
  eval_cfc
  simp only [Algebra.algebraMap_eq_smul_one,pow_succ,pow_zero,
    mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  module

lemma gaps (hm : 0 ≤ M) (hu : M ≤ 1) (hr : 0 ≤ r) (hn : r ≤ 1/6 ∨ r = 1/5) :
    Cert (B r • (1 : Mat m K) - cfc (P r) M) (fun x => M *ᵥ x = x) ∧
    Cert (B r • (1 : Mat m K) - cfc (N r) M) (fun x => x = 0) := by
  have h : IsSelfAdjoint M := hm.posSemidef.isHermitian
  have ht : r ≤ 1/5 := by rcases hn with g | g <;> linarith
  have lo := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M h).mp hm
  have hi : ∀ s ∈ spectrum ℝ M, s ≤ 1 :=
    (le_algebraMap_iff_spectrum_le h).mp (by simpa using hu)
  have gp (s) (hs : s ∈ spectrum ℝ M) : 0 < qP r s / beta r :=
    div_pos (qP_pos hr hn (lo s hs) (hi s hs)) (beta_pos ht)
  have gn (s) (hs : s ∈ spectrum ℝ M) : 0 < B r - N r s := by
    rw [N_gap hr]
    exact div_pos (qN_pos hr hn (lo s hs) (hi s hs)) (by positivity)
  have pe : B r • (1 : Mat m K) - cfc (P r) M = cfc (fun s => B r - P r s) M := by
    rw [cfc_sub _ _ _ (by fun_prop) (by unfold P; fun_prop),cfc_const ..,
      Algebra.algebraMap_eq_smul_one]
  have ne : B r • (1 : Mat m K) - cfc (N r) M = cfc (fun s => B r - N r s) M := by
    rw [cfc_sub _ _ _ (by fun_prop) (by unfold N; fun_prop),cfc_const ..,
      Algebra.algebraMap_eq_smul_one]
  rw [pe,ne]
  constructor
  · refine ⟨cfc_nonneg ?_, fun x hx => ?_⟩
    · intro s hs
      rw [P_gap ht]
      exact mul_nonneg (sub_nonneg.mpr (hi s hs)) (gp s hs).le
    have u := (isUnit_cfc_iff (fun s => qP r s / beta r) M
      (by unfold qP; fun_prop) h).mpr (fun s hs => (gp s hs).ne')
    have e : (fun s => B r - P r s) = fun s => (qP r s / beta r)*(1-s) :=
      funext fun s => by rw [P_gap ht,mul_comm]
    rw [e,cfc_mul _ _ _ (by unfold qP; fun_prop) (by fun_prop),cfc_sub ..,
      cfc_const_one ..,cfc_id' ..,← mulVec_mulVec] at hx
    have eq := Matrix.mulVec_injective_of_isUnit u (hx.trans (mulVec_zero _).symm)
    rwa [sub_mulVec,one_mulVec,sub_eq_zero,eq_comm] at eq
  · refine ⟨cfc_nonneg (fun s hs => (gn s hs).le), fun x hx => ?_⟩
    have u := (isUnit_cfc_iff (fun s => B r - N r s) M (by unfold N; fun_prop) h).mpr
      fun s hs => (gn s hs).ne'
    exact Matrix.mulVec_injective_of_isUnit u (hx.trans (mulVec_zero _).symm)
