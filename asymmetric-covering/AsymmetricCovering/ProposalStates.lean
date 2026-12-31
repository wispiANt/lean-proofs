module
public import AsymmetricCovering.ProposalLoss
public import AsymmetricCovering.Paint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Bad destination sets for the two branches of the coloring rule. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) (W₀ W : Finset K) (j : I)

def firstReject (U : Type) [Fintype U] (z : First.Draw I K) (es : Hist₀ I W₀) :
    Finset (State I K U) :=
  univ.filter fun x => (x.1,x.2.1) ∈ First.discarded T.frame W₀ W j z es

theorem first_reject_count (U : Type) [Fintype U] (z : First.Draw I K) (es : Hist₀ I W₀) :
    (T.firstReject W₀ W j U z es).card = Fintype.card (I → U) *
      (First.discarded T.frame W₀ W j z es).card := by
  let S := First.discarded T.frame W₀ W j z es
  let f := fun x : State I K U => (x.2.2,(x.1,x.2.1))
  let g := fun y : (I → U) × First.Pt I K => (y.2.1,y.2.2,y.1)
  have h : (T.firstReject W₀ W j U z es).card = ((univ : Finset (I → U)) ×ˢ S).card := by
    refine card_bij' (fun x _ => f x) (fun y _ => g y) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · exact fun x hx => mem_product.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_product.mp hy).2⟩
  rw [h,card_product,card_univ]

def firstMean (U : Type) [Fintype U] (s : ℕ) (z : First.Draw I K) :=
  Board.mean univ (s*Fintype.card (First.Pt I K))
    (fun es => ((T.firstReject W₀ W j U z es).card:ℝ))

theorem firstMean_eq (U : Type) [Fintype U] (s : ℕ) (z : First.Draw I K) :
    T.firstMean W₀ W j U s z = Fintype.card (I → U) *
      First.discardedMean T.frame W₀ W j s z := by
  have h := Board.mean_linear (P := (univ : Finset (First.Slot I K W₀)))
    (s*Fintype.card (First.Pt I K))
    (fun es => ((First.discarded T.frame W₀ W j z es).card:ℝ))
    (fun _ => 0) (Fintype.card (I → U)) 0
  simp only [zero_mul,add_zero] at h
  unfold firstMean
  simp_rw [first_reject_count,Nat.cast_mul]
  exact h

theorem first_reject_bound (U : Type) [Fintype U] (s : ℕ) (p α ξ : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (hm : (∑ z, First.law (fun _ => trial p) (trial α) z *
      First.missed T.frame W₀ s z) ≤ ξ * Fintype.card (First.Pt I K)) :
    ∑ z, First.law (fun _ => trial p) (trial α) z * T.firstMean W₀ W j U s z ≤
      Fintype.card (State I K U) * (ξ + Fintype.card Fˣ*p +
        Fintype.card (Dir F I)*p*(1-(W.card:ℝ)/Fintype.card K)) := by
  let m : Space I K → Bool → ℝ := fun _ => trial p
  have h := First.proposal_loss T.frame W₀ W j (Fintype.card Fˣ) s (First.tower_row T j)
    m (fun _ => trial_sum p) (trial α) (trial_sum _) p (fun _ => rfl)
    (fun _ => trial_pos hp) (trial_pos ha) ξ hm
  simp_rw [firstMean_eq,mul_left_comm (First.law _ _ _)]
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  simp only [State,First.Pt,Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq (by ring)

variable [Fintype Iˣ]

def secondReject (d : Draw F I K U) (t : Hist₁ I U W) : Finset (State I K U) :=
  univ.filter fun x => First.reservations (base d) x.1 x.2.1 ∧
    T.secondAt W d t x.1 x.2.1 x.2.2 = none

theorem reject_cover (z : First.Draw I K) (s : Hist₀ I W₀) (t : Hist₁ I U W)
    (B : Exclusions F I K U) (x : State I K U) (h : ¬ T.keeps W₀ W z s t x B j) :
    x ∈ T.firstReject W₀ W j U z s ∨ x ∈ T.secondReject W (asDraw z B) t := by
  by_cases hu : First.reservations z x.1 x.2.1
  · rw [keeps,ite_eq_left hu,not_not] at h
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,hu,h⟩)
  rw [keeps,ite_eq_right hu,not_or] at h
  apply Or.inl
  by_contra hr
  rcases First.retained T.frame W₀ W j z s (x.1,x.2.1) hu
    (fun hh => hr (mem_filter.mpr ⟨mem_univ _,hh⟩)) with ⟨w,hw⟩|hp
  · exact h.1 (Option.ne_none_iff_exists'.mpr ⟨w,hw⟩)
  · exact h.2 hp

theorem second_reject_count (d : Draw F I K U) (t : Hist₁ I U W) :
    ((T.secondReject W d t).card:ℝ) ≤
      (T.secondOffers (seed W d) U (capSize I K)).unmatched (T.liveSet (seed W d) d.2.2) d.2.2 t := by
  let o := T.secondOffers (seed W d) U (capSize I K)
  let S := (T.liveSet (seed W d) d.2.2).filter fun v => o.run d.2.2 t v = none
  change ((T.secondReject W d t).card:ℝ) ≤ (S.card:ℝ)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => Sum.inl ((x.1,x.2.2),x.2.1)) ?_ ?_
  · intro x hx
    obtain ⟨hu,he⟩ := (mem_filter.mp hx).2
    have hn := (Web.no_winner (T.secondWeb U) o d.2.2 t rfl ((x.1,x.2.2),x.2.1)).mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),hu⟩,hn⟩
  · rintro ⟨h,z,c⟩ _ ⟨h',z',c'⟩ _ hh
    simpa [and_assoc,and_left_comm,and_comm] using hh

end
end AsymmetricCovering.Geometry.Tower
