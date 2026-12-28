module

public import Padding

@[expose] public section

open MeasureTheory Finset
noncomputable section
namespace TwoColours
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}

def bill (C : Clock r) (R : ℝ → ℝ) (U : Finset V) (p m : Finset V → ℝ)
    (u : Finset V → V → ℝ) (z : Finset V → ℝ) :=
  let H := fun J => C.h (p J)
  let W := fun J => 2^r*(1-p J)^r
  let I := fun j J => W J * primitive U.card j (eta C (p J))
  let a := fun J => H J ^ J.card
  let g := fun J => factor r U.card J.card (p J) (H J)
  W ∅ + (∑ J ∈ U.powerset, g J*a J*(R (p J)*m J*z J^(U \ J).card)) +
    ∑ J ∈ U.powerset, ∑ i ∈ U \ J,
      (I J.card (insert i J) - I J.card J +
        g J*a J*early (U \ J) (u J) (1-H J) (z J) (R (p J)) i)

theorem box_bill {R : ℝ → ℝ} (hR : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R t)
    (U : Finset V) (hu : U.card < r) (p m : Finset V → ℝ)
    (u : Finset V → V → ℝ) (z : Finset V → ℝ)
    (hp : ∀ J, p J ∈ Set.Ioo (0:ℝ) 1) (hm : ∀ J, m J ∈ Set.Icc (0:ℝ) 1)
    (hn : ∀ J i, 0 ≤ u J i) :
    boxCost r U p (fun J => C.h (p J)) u (fun J => R (p J) * m J) ≤
      bill C R U p m u z := by
  let H := fun J => C.h (p J)
  let a := fun J : Finset V => H J^J.card
  let g := fun J : Finset V => factor r U.card J.card (p J) (H J)
  let P := fun J => a J * ∏ i ∈ U \ J, u J i
  have hh (J) : 0 < H J := C.hpos (Set.Ioo_subset_Icc_self (hp J))
  have hg (J) : 0 ≤ g J := by
    have h1 : 0 ≤ 1-p J/H J := sub_nonneg.mpr ((div_le_one (hh J)).mpr (C.above _ (hp J)))
    have h2 := (sub_pos.mpr (hp J).2).le
    change 0 ≤ (2:ℝ)^r * ((1-p J/H J)^J.card * (1-p J)^(r-U.card))
    positivity
  exact trace_cost U P g a (fun J => R (p J)) m
    (fun J => 1-H J) z (fun J => 2^r*(1-p J)^r) (fun J => eta C (p J)) u
    (fun J _ => pow_nonneg (hh J).le _) (fun J _ => hg J) (fun J _ => hR _ (hp J))
    (fun J _ => hm J) (fun J _ i _ => hn J i) (fun _ _ => le_rfl)
    (fun J hJ => factor_late (C := C) hJ hu (hp J))

abbrev Dummies (r : ℕ) (U : Finset V) := Fin (r-1-U.card)
def pad (r : ℕ) (U : Finset V) := U.disjSum (univ : Finset (Dummies r U))

def paddedBill (C : Clock r) (R : ℝ → ℝ) (T : Family V) (w : Finset V → ℝ)
    (π : Finset V → ℝ) (U : Finset V) (L : List V)
    (z : ℕ → ℝ → ℝ) (σ : V → ℝ) :=
  let Q := forced π U L σ
  let p := fun J => π (Q J)
  let H := fun J => C.h (p J)
  let m := fun J => overlap r T w (Q J) (p J) (H J) (C.τ (p J)) U
  let u := fun J i => 1-C.h (threshold π σ i J (outsideOrder U L σ))
  bill C R (pad r U) (fun J => p J.toLeft) (fun J => m J.toLeft) (padded H u)
    (fun J => z J.card (p J.toLeft))

variable [Fintype V] {R : ℝ → ℝ} {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

theorem padded_bound (hw : ∀ S ∈ T, 0 ≤ w S) (ht : ∀ S ∈ T, S.card < r)
    (hπ : C.Roots T w π) (hR : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p)
    {U : Finset V} (hu : U ∈ T) (L : List V) (cover : ∀ i ∈ U, i ∈ L)
    (σ : V → ℝ) (z : ℕ → ℝ → ℝ) :
    (∫ t, unitCost C R T w π U (outcome π L (resample U σ t)) ∂iid C.distribution.measure) ≤
      paddedBill C R T w π U L z σ := by
  let Q := forced π U L σ
  let p := fun J => π (Q J)
  let H := fun J => C.h (p J)
  let B := (univ : Finset (Dummies r U))
  have hj := ht U hu
  have hk : U.card+B.card < r := by simp [B,Dummies]; omega
  have hk' : (pad r U).card < r := by rw [pad,card_disjSum]; exact hk
  have hp (J) : p J ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hh (J) (_ : J ⊆ U) : 0 < H J := C.hpos (Set.Ioo_subset_Icc_self (hp J))
  have hb := conditional_box hw ht hπ hR L cover σ
  dsimp only at hb
  rw [padding U B hk.le _ H _ _ hh] at hb
  unfold paddedBill
  dsimp only
  refine hb.trans (box_bill hR _ hk' _ _ _ _ (fun J => hp J.toLeft)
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

end TwoColours
