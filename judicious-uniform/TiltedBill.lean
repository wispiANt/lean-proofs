module

public import Bill
public import Forcing

@[expose] public section

/- Adapted from TwoColours.bill and conditional_box. Multiply both the
   base factor and the potential W by the same root-dependent tilt. -/

open MeasureTheory Finset
noncomputable section
namespace AllColours
open TwoColours
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}

def tiltBill (C : Clock r) (R F : ℝ → ℝ) (U : Finset V) (p m : Finset V → ℝ)
    (u : Finset V → V → ℝ) (z : Finset V → ℝ) :=
  let H := fun J => C.h (p J)
  let W := fun J => F (p J) * (2^r*(1-p J)^r)
  let I := fun j J => W J * primitive U.card j (eta C (p J))
  let a := fun J => H J ^ J.card
  let g := fun J => F (p J) * factor r U.card J.card (p J) (H J)
  W ∅ + (∑ J ∈ U.powerset, g J*a J*(R (p J)*m J*z J^(U \ J).card)) +
    ∑ J ∈ U.powerset, ∑ i ∈ U \ J,
      (I J.card (insert i J) - I J.card J +
        g J*a J*early (U \ J) (u J) (1-H J) (z J) (R (p J)) i)

theorem box_tiltBill {R F : ℝ → ℝ} (hf : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ F t) (hR : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R t)
    (U : Finset V) (hu : U.card < r) (p m : Finset V → ℝ)
    (u : Finset V → V → ℝ) (z : Finset V → ℝ)
    (hp : ∀ J, p J ∈ Set.Ioo (0:ℝ) 1) (hm : ∀ J, m J ∈ Set.Icc (0:ℝ) 1)
    (hn : ∀ J i, 0 ≤ u J i) :
    boxCost r U p (fun J => C.h (p J)) u (fun J => F (p J) * (1+R (p J) * m J) - 1) ≤
      tiltBill C R F U p m u z := by
  let H := fun J => C.h (p J)
  let a := fun J : Finset V => H J^J.card
  let g := fun J : Finset V => F (p J) * factor r U.card J.card (p J) (H J)
  let P := fun J => a J * ∏ i ∈ U \ J, u J i
  have hh (J) : 0 < H J := C.hpos (Set.Ioo_subset_Icc_self (hp J))
  have hg (J) : 0 ≤ g J := by
    have h1 : 0 ≤ 1-p J/H J := sub_nonneg.mpr ((div_le_one (hh J)).mpr (C.above _ (hp J)))
    have h2 := (sub_pos.mpr (hp J).2).le
    apply mul_nonneg (hf _ (hp J))
    change 0 ≤ (2:ℝ)^r * ((1-p J/H J)^J.card * (1-p J)^(r-U.card))
    positivity
  apply le_trans _ (trace_cost U P g a (fun J => R (p J)) m
    (fun J => 1-H J) z (fun J => F (p J) * (2^r*(1-p J)^r)) (fun J => eta C (p J)) u
    (fun J _ => pow_nonneg (hh J).le _) (fun J _ => hg J) (fun J _ => hR _ (hp J))
    (fun J _ => hm J) (fun J _ i _ => hn J i) (fun _ _ => le_rfl)
    (fun J hJ => by
      unfold g
      rw [mul_assoc (F _),mul_assoc (F _),mul_assoc (F _)]
      exact congrArg (F (p J) * ·) (factor_late (C := C) hJ hu (hp J))))
  refine le_of_eq (sum_congr rfl fun J _ => ?_)
  unfold P a g H
  ring

def paddedTilt (C : Clock r) (R F : ℝ → ℝ) (T : Family V) (w : Finset V → ℝ)
    (π : Finset V → ℝ) (U : Finset V) (L : List V)
    (z : ℕ → ℝ → ℝ) (σ : V → ℝ) :=
  let Q := forced π U L σ
  let p := fun J => π (Q J)
  let H := fun J => C.h (p J)
  let m := fun J => overlap r T w (Q J) (p J) (H J) (C.τ (p J)) U
  let u := fun J i => 1-C.h (threshold π σ i J (outsideOrder U L σ))
  tiltBill C R F (pad r U) (fun J => p J.toLeft) (fun J => m J.toLeft) (padded H u)
    (fun J => z J.card (p J.toLeft))

variable [Fintype V] {R F : ℝ → ℝ} {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

theorem conditional_tilt (hf : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ F t) (hw : ∀ S ∈ T, 0 ≤ w S) (ht : ∀ S ∈ T, S.card < r)
    (hπ : C.Roots T w π) (hR : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p)
    {U : Finset V} (L : List V) (cover : ∀ i ∈ U, i ∈ L) (σ : V → ℝ) :
    let Q := forced π U L σ
    let p := fun J => π (Q J)
    let H := fun J => C.h (p J)
    let m := fun J => R (p J) * overlap r T w (Q J) (p J) (H J) (C.τ (p J)) U
    let u := fun J i => 1-C.h (threshold π σ i J (outsideOrder U L σ))
    (∫ t, F (π (outcome π L (resample U σ t))) * unitCost C R T w π U (outcome π L (resample U σ t)) ∂iid C.distribution.measure) ≤
      boxCost r U p H u (fun J => F (p J) * (1+m J) - 1) := by
  intro Q p H m u
  rw [partition π C.distribution.measure (hπ.anti hw) U L cover σ (fun Q => F (π Q) * unitCost C R T w π U Q)]
  refine sum_le_sum fun J hj => ?_
  rw [unit_eq (forced_inter π U L σ (mem_powerset.mp hj))]
  have hp := (hπ (Q J)).1
  have h1 : 0 ≤ 1-p J/H J := sub_nonneg.mpr
    ((div_le_one (C.hpos (Set.Ioo_subset_Icc_self hp))).mpr (C.above _ hp))
  have h2 : 0 ≤ 1-p J := (sub_pos.mpr hp.2).le
  have h3 : 0 ≤ m J := mul_nonneg (hR _ hp) (overlap_bounds hw ht hπ (Q J) U).1
  have h4 : 0 ≤ factor r U.card J.card (p J) (H J) * (1+m J) := by unfold factor; positivity
  have h5 := mul_le_mul_of_nonneg_right (conditional_run hπ hw U J σ L cover)
    (mul_nonneg (hf _ hp) h4)
  apply h5.trans
  change (H J^J.card * ∏ i ∈ U \ J, u J i) * (F (p J) * (factor r U.card J.card (p J) (H J) * (1+m J))) ≤ (H J^J.card * ∏ i ∈ U \ J, u J i) *
    (factor r U.card J.card (p J) (H J) * (1+(F (p J) * (1+m J) - 1)))
  exact le_of_eq (by ring)

theorem tilted_bound (hf : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ F t) (hw : ∀ S ∈ T, 0 ≤ w S) (ht : ∀ S ∈ T, S.card < r)
    (hπ : C.Roots T w π) (hR : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p)
    {U : Finset V} (hu : U ∈ T) (L : List V) (cover : ∀ i ∈ U, i ∈ L)
    (σ : V → ℝ) (z : ℕ → ℝ → ℝ) :
    (∫ t, F (π (outcome π L (resample U σ t))) * unitCost C R T w π U (outcome π L (resample U σ t)) ∂iid C.distribution.measure) ≤
      paddedTilt C R F T w π U L z σ := by
  let Q := forced π U L σ
  let p := fun J => π (Q J)
  let H := fun J => C.h (p J)
  let B := (univ : Finset (Dummies r U))
  have hj := ht U hu
  have hk : U.card+B.card < r := by simp [B,Dummies]; omega
  have hk' : (pad r U).card < r := by rw [pad,card_disjSum]; exact hk
  have hp (J) : p J ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hh (J) (_ : J ⊆ U) : 0 < H J := C.hpos (Set.Ioo_subset_Icc_self (hp J))
  have hb := conditional_tilt hf hw ht hπ hR L cover σ
  dsimp only at hb
  rw [padding U B hk.le _ H _ _ hh] at hb
  unfold paddedTilt
  dsimp only
  refine hb.trans (box_tiltBill hf hR _ hk' _ _ _ _ (fun J => hp J.toLeft)
    (fun J => overlap_bounds hw ht hπ (Q J.toLeft) U) ?_)
  intro J i
  have bnd (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : 0 ≤ 1-C.h v :=
    sub_nonneg.mpr ((C.hm hv (by simp) hv.2).trans_eq C.h1)
  cases i with
  | inl i =>
    have h1 : 0 < threshold π σ i J.toLeft (outsideOrder U L σ) :=
      threshold_pos (fun P => (hπ P).1.1) _ _ _
    have h2 : threshold π σ i J.toLeft (outsideOrder U L σ) ≤ p J.toLeft :=
      threshold_le_root (hπ.anti hw) (schedule_ordered _ _) i J.toLeft
    exact bnd _ ⟨h1.le,h2.trans (hp _).2.le⟩
  | inr i => exact bnd _ (Set.Ioo_subset_Icc_self (hp J.toLeft))

end AllColours
