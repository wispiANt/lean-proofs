module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import FixedProof.Scores.MaxC
public import FixedProof.Scores.LatA
public import Mathlib.Data.Finset.NoncommProd

@[expose] public section

/-! A mean-square estimate for a product of commuting involutions.
The estimate is useful after conditioning on a matching in Lemma 45. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def changeSq (g : Ω → ℝ) (s : Equiv.Perm Ω) : ℝ :=
  EE (fun w => (g (s w) - g w) ^ 2)

theorem changeSq_eq (g : Ω → ℝ) (s : Equiv.Perm Ω) :
    changeSq g s = 2 * EE (fun w => g w ^ 2) - 2 * EE (fun w => g (s w) * g w) := by
  unfold changeSq
  have e : (fun w => (g (s w) - g w) ^ 2) =
      fun w => (g (s w) ^ 2 + g w ^ 2) - 2 * (g (s w) * g w) := by funext w; ring
  rw [e, EE_sub, EE_add, EE_mul]
  change EΩ (fun w => g (s w) ^ 2) + _ - _ = _
  rw [EΩ_perm s (fun w => g w ^ 2)]
  unfold EΩ EE
  ring

theorem changeSq_mul {s t : Equiv.Perm Ω} (hs : ∀ w, s (s w) = w)
    (hst : Commute s t) (g : Ω → ℝ) :
    changeSq g (s * t) ≤ changeSq g s + changeSq g t := by
  let d := fun w => g (s w) - g w
  have equiv (w : Ω) : s (t w) = t (s w) := DFunLike.congr_fun hst.eq w
  have product : EE (fun w => d (t w) * d w) =
      2 * EE (fun w => g (t w) * g w) - 2 * EE (fun w => g (s (t w)) * g w) := by
    have h1 := EΩ_perm s (fun w => g (t w) * g w)
    have h2 := EΩ_perm s (fun w => g (s (t w)) * g w)
    change EE (fun w => g (t (s w)) * g (s w)) = _ at h1
    change EE (fun w => g (s (t (s w))) * g (s w)) = _ at h2
    have e1 : (fun w => g (s (t w)) * g (s w)) = fun w => g (t (s w)) * g (s w) :=
      funext fun w => by rw [equiv]
    have e2 : (fun w => g (s (t (s w))) * g (s w)) = fun w => g (t w) * g (s w) :=
      funext fun w => by rw [← equiv, hs]
    rw [e2] at h2
    have split : (fun w => d (t w) * d w) =
        fun w => (g (s (t w)) * g (s w) - g (s (t w)) * g w) -
          g (t w) * g (s w) + g (t w) * g w := by funext w; dsimp [d]; ring
    rw [split, EE_add, EE_sub, EE_sub, e1, h1, h2]
    unfold EΩ EE
    ring
  have le : EE (fun w => d (t w) * d w) ≤ EE (fun w => d w ^ 2) := by
    have h := EE_mono (f := fun w => d (t w) * d w)
      (f' := fun w => (d (t w) ^ 2 + d w ^ 2) / 2) fun w => by
        nlinarith [sq_nonneg (d (t w) - d w)]
    rw [show (fun w => (d (t w) ^ 2 + d w ^ 2) / 2) =
      (fun w => (1 / 2 : ℝ) * (d (t w) ^ 2 + d w ^ 2)) from funext fun w => by ring,
      EE_mul, EE_add] at h
    have ht := EΩ_perm t (fun w => d w ^ 2)
    change EE (fun w => d (t w) ^ 2) = EE (fun w => d w ^ 2) at ht
    rw [ht] at h
    linarith
  rw [product] at le
  change 2 * EE (fun w => g (t w) * g w) - 2 * EE (fun w => g (s (t w)) * g w) ≤
    changeSq g s at le
  rw [changeSq_eq g (s * t), changeSq_eq g t]
  simp only [Equiv.Perm.mul_apply]
  linarith

theorem commute_prod {I : Type*} (s : I → Equiv.Perm Ω)
    (comm : ∀ i j, Commute (s i) (s j)) (J : Finset I) (i : I) :
    Commute (s i) (J.noncommProd s (fun j _ k _ _ => comm j k)) := by
  classical
  induction J using Finset.induction_on with
  | empty => erw [noncommProd_empty]; exact Commute.one_right _
  | insert j J hj ih =>
    erw [noncommProd_insert_of_notMem _ _ _ _ hj]
    exact (comm i j).mul_right ih

theorem changeSq_prod {I : Type*} (s : I → Equiv.Perm Ω)
    (comm : ∀ i j, Commute (s i) (s j)) (inv : ∀ i w, s i (s i w) = w)
    (J : Finset I) (g : Ω → ℝ) :
    changeSq g (J.noncommProd s (fun j _ k _ _ => comm j k)) ≤ ∑ i ∈ J, changeSq g (s i) := by
  classical
  induction J using Finset.induction_on with
  | empty => erw [noncommProd_empty]; simp [changeSq, EE_const]
  | insert i J hi ih =>
    erw [noncommProd_insert_of_notMem _ _ _ _ hi, sum_insert hi]
    exact (changeSq_mul (inv i) (commute_prod s comm J i) g).trans (add_le_add_right ih _)

theorem wt_mem {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) (i : I) :
    ∑ J : Finset I, (if i ∈ J then wt p J else 0) = p := by
  let S := (univ : Finset I).erase i
  have hi : i ∉ S := notMem_erase _ _
  have hS : insert i S = univ := insert_erase (mem_univ i)
  rw [← powerset_univ, ← hS, sum_powerset_insert hi]
  have hnot (J : Finset I) (hJ : J ∈ S.powerset) : i ∉ J :=
    fun h => hi (mem_powerset.1 hJ h)
  have hd (J : Finset I) (hJ : J ∈ S.powerset) : univ \ insert i J = S \ J := by
    ext a
    simp [S, and_comm]
  have left : ∑ J ∈ S.powerset, (if i ∈ J then wt p J else 0) = 0 := by
    apply sum_eq_zero
    intro J hJ
    rw [if_neg (hnot J hJ)]
  have right : ∑ J ∈ S.powerset, (if i ∈ insert i J then wt p (insert i J) else 0) =
      p * ∑ J ∈ S.powerset, p ^ J.card * (1 - p) ^ (S \ J).card := by
    rw [mul_sum]
    apply sum_congr rfl
    intro J hJ
    rw [if_pos (mem_insert_self _ _), wt, card_insert_of_notMem (hnot J hJ), hd J hJ, pow_succ]
    ring
  rw [left, right, zero_add]
  have hprod := prod_add (fun _ : I => p) (fun _ => 1 - p) S
  simp only [prod_const, add_sub_cancel, one_pow] at hprod
  rw [← hprod, mul_one]

theorem weighted_changeSq {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → Equiv.Perm Ω) (comm : ∀ i j, Commute (s i) (s j))
    (inv : ∀ i w, s i (s i w) = w) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (g : Ω → ℝ) :
    ∑ J : Finset I, wt p J * changeSq g (J.noncommProd s (fun j _ k _ _ => comm j k)) ≤
      p * ∑ i, changeSq g (s i) := by
  refine (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
    (changeSq_prod s comm inv J g) (wt_nonneg hp hp' J)).trans_eq ?_
  simp_rw [mul_sum]
  calc
    (∑ J : Finset I, ∑ i ∈ J, wt p J * changeSq g (s i)) =
        ∑ J : Finset I, ∑ i, (if i ∈ J then wt p J else 0) * changeSq g (s i) := by
      apply sum_congr rfl
      intro J _
      rw [← sum_subset (subset_univ J) (fun i _ hi => by simp [hi])]
      exact sum_congr rfl fun i hi => by rw [if_pos hi]
    _ = ∑ i : I, ∑ J : Finset I, (if i ∈ J then wt p J else 0) * changeSq g (s i) := sum_comm
    _ = _ := by simp_rw [← sum_mul, wt_mem]

end Exchange
