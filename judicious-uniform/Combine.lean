module

public import UnequalAllocation
public import Early
public import Intersections

@[expose] public section

open Finset MeasureTheory TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w π : Finset V → ℝ} {b : ℝ}

structure Rates where
  H : ℝ → ℝ
  R : ℝ → ℝ
  z : Prices
  dh : ℝ → ℝ
  dY : ℝ → ℝ
  dη : ℝ → ℝ
  cut : ℝ

namespace Rates
variable (D : Rates)
def weight (C : Clock r) (b : ℝ) (j : ℕ) (p : ℝ) :=
  multiplier r b D.H p * factor r (r-1) j p (C.h p) * C.h p ^ j
def late (C : Clock r) (b : ℝ) (j : ℕ) (p : ℝ) :=
  D.weight C b j p * (D.R p * D.z j p^(r-1-j))
def density (C : Clock r) (b : ℝ) (j : ℕ) :=
  ordinary (r-1) j (potential r b D.H) (eta C) D.dY D.dη
def extra (C : Clock r) (b : ℝ) (j : ℕ) (p : ℝ) :=
  refusal (r-1-j) C.h D.dh (D.z j p) (D.R p) (D.weight C b j p)
def cost (C : Clock r) (b : ℝ) (j : ℕ) (l p : ℝ) :=
  ∫ v in l..p, D.density C b j v + D.extra C b j p v
def boundary (C : Clock r) (b : ℝ) (j : ℕ) (v : ℝ) :=
  potential r b D.H v * primitive (r-1) j (eta C v)

open Set in
structure Smooth (C : Clock r) (b : ℝ) : Prop where
  gap : D.cut ∈ Icc (0:ℝ) 1 ∧ C.h D.cut = C.h 0
  surv : ∀ j < r-1, ∀ p ∈ Ioo (0:ℝ) 1, 1-C.h p ≤ D.z j p
  mono : ∀ j < r-1, AntitoneOn (D.boundary C b j) (Ico D.cut 1)
  cont : ∀ j < r-1, ContinuousOn (D.boundary C b j) (Ioo 0 1)
  hder : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt C.h (D.dh v) (Ioi v) v
  yder : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (potential r b D.H) (D.dY v) (Ioi v) v
  eder : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (eta C) (D.dη v) (Ioi v) v
  integ : ∀ j < r-1, ∀ l p : ℝ, 0 < l → l ≤ p → p < 1 →
    IntegrableOn (D.density C b j) (Icc l p) ∧ IntegrableOn (D.extra C b j p) (Icc l p)

variable {D}
/- Adapted from Dominate.lean. -/
lemma Smooth.dominate (h : D.Smooth C b)
    (reg : ∀ j < r-1, Clock.Regular (D.cost C b j)) (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {U : Finset V} (hu : U.card < r) (L : List V) (t : V → ℝ)
    (gap : ∀ i, t i ≤ 0 ∨ D.cut ≤ t i) :
    paddedTilt C D.R (multiplier r b D.H) T w π U L D.z t - potential r b D.H (π (forced π U L t ∅)) ≤
      ∑ S ∈ T, account C T w π U L (D.cost C b) (D.late C b) S t := by
  rw [accounts_eq hπ hw hu L _ _ reg]
  let P := pad r U
  let Q := fun J : Finset (Slots r U) => forced π U L t J.toLeft
  let p := fun J => π (Q J)
  let m := fun J => overlap r T w (Q J) (p J) (C.h (p J)) (C.τ (p J)) U
  let u := padded (D := Dummies r U) (fun J => C.h (π (forced π U L t J)))
    (fun J i => 1-C.h (threshold π t i J (outsideOrder U L t)))
  have hp : P.card = r-1 := pad_card hu
  change tiltBill C D.R (multiplier r b D.H) P p m u (fun J => D.z J.card (p J)) - potential r b D.H (π (forced π U L t ∅)) ≤
    (∑ J ∈ P.powerset, D.late C b J.card (p J) * m J) +
    ∑ J ∈ P.powerset, ∑ i ∈ P \ J, thresholdCost π U L (D.cost C b) t J i
  unfold tiltBill
  dsimp only
  have he : p ∅ = π (forced π U L t ∅) := by
    have hz : (∅ : Finset (Slots r U)).toLeft = ∅ := by ext; simp
    simp [p,Q,hz]
  rw [potential,he,add_assoc,add_sub_cancel_left]
  refine add_le_add (le_of_eq (sum_congr rfl fun J hj => ?_)) (sum_le_sum fun J hj => ?_)
  · rw [card_sdiff_of_subset (mem_powerset.mp hj),hp]
    unfold late weight
    ring
  · have hJ := mem_powerset.mp hj
    refine sum_le_sum fun i hi => ?_
    have hk := card_le_card (insert_subset (mem_sdiff.mp hi).1 hJ)
    rw [hp,card_insert_of_notMem (mem_sdiff.mp hi).2] at hk
    rw [hp]
    change D.boundary C b J.card (p (insert i J)) - D.boundary C b J.card (p J) +
        D.weight C b J.card (p J) * early (P \ J) (u J) (1-C.h (p J))
          (D.z J.card (p J)) (D.R (p J)) i ≤ _
    have hj' : J.card < r-1 := by omega
    have hpj : p J ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
    have hs (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : C.h v ≤ 1 :=
      (C.hm hv (by simp) hv.2).trans_eq C.h1
    have hz := pow_le_pow_left₀ (sub_nonneg.mpr (hs _ (Set.Ioo_subset_Icc_self hpj)))
      (h.surv _ hj' _ hpj) (r-1-J.card)
    cases i with
    | inl i =>
      let b' := threshold π t i J.toLeft (outsideOrder U L t)
      have he' : p (insert (Sum.inl i) J) =
          π (forced π U L t (insert i J.toLeft)) := by simp [p,Q]
      have hb : b' ≤ p J := threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _
      have h0 : 0 < b' := threshold_pos (fun A => (hπ A).1.1) _ _ _
      have sub : Set.Icc b' (p J) ⊆ Set.Ioo (0:ℝ) 1 :=
        fun _ hv => ⟨h0.trans_le hv.1,hv.2.trans_lt hpj.2⟩
      have sub' := sub.trans Set.Ioo_subset_Icc_self
      have int := h.integ _ hj' _ _ h0 hb hpj.2
      rw [he']
      have hh := refusal_bound J.toLeft (P \ J) (by rw [card_sdiff_of_subset hJ,hp]; omega)
        (u J) C.h D.dh (D.z J.card (p J)) (D.R (p J)) (D.weight C b J.card (p J))
        i (Sum.inl i) (hπ.anti hw) (fun A => (hπ A).1)
        (schedule_ordered t (L.filter fun i => decide (i ∉ U))) (fun j _ => gap j)
        (r-1) J.card _ _ D.dY D.dη (h.mono _ hj')
        ((h.cont _ hj').mono sub) (fun v hv => h.yder v (sub (Set.Ioo_subset_Icc_self hv)))
        (fun v hv => h.eder v (sub (Set.Ioo_subset_Icc_self hv))) int.1 rfl
        (by rw [card_sdiff_of_subset hJ,hp]; exact hz)
        (C.hc.mono sub') (C.hm.mono sub') (fun v hv => hs v (sub' hv))
        (fun v hv => h.hder v (sub (Set.Ioo_subset_Icc_self hv)))
        (by rw [card_sdiff_of_subset hJ,hp]; exact int.2)
      rw [card_sdiff_of_subset hJ,hp] at hh
      exact hh
    | inr i =>
      have he' : p (insert (Sum.inr i) J) = p J := by simp [p,Q]
      have hu' : u J (Sum.inr i) = 1-C.h (p J) := rfl
      unfold early
      rw [card_sdiff_of_subset hJ,hp]
      rw [he',hu',sub_self,sub_self,max_eq_left (sub_nonpos.mpr hz)]
      simp [thresholdCost]

end Rates
end AllColours
