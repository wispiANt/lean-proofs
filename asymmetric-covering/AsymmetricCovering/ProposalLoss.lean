module
public import AsymmetricCovering.ProposalLaw
public import AsymmetricCovering.Winners
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096

/-! Discard all ambiguous points with any unusable proposal. At every other
unreserved destination, either a match exists or every proposal is usable. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (W₀ W : Finset K) (j : I)

abbrev Slot (I : Type) [DecidableEq I] [Fintype I] (K : Type) [Fintype K] (W₀ : Finset K) :=
  Web.Edge (Pt I K) W₀ (Web.pad (Pt I K) W₀ (Fintype.card K))

def goodProposal (z : Draw I K) (x : Pt I K) : Prop :=
  (∃ a, marks z x.1 (foot F a x.2)) ∧
    ∀ a, marks z x.1 (foot F a x.2) → F.row a ≠ j ∧ height F a x.2 ∈ W

def discarded (z : Draw I K) (es : List (Slot I K W₀)) : Finset (Pt I K) :=
  univ.filter fun x => ¬ reservations z x.1 x.2 ∧
    (offers F W₀ z).run (fun _ => ()) es (.inl x) = none ∧ ¬ goodProposal F W j z x

theorem retained (z : Draw I K) (es : List (Slot I K W₀)) (x : Pt I K)
    (hu : ¬ reservations z x.1 x.2) (hr : x ∉ discarded F W₀ W j z es) :
    (∃ w, Web.targetOf ((offers F W₀ z).run (fun _ => ()) es (.inl x)) = some w) ∨
      goodProposal F W j z x := by
  cases he : Web.targetOf ((offers F W₀ z).run (fun _ => ()) es (.inl x)) with
  | some w => exact Or.inl ⟨w,rfl⟩
  | none =>
    have hn := (Web.no_winner (lineWeb F I) (offers F W₀ z)
      (fun _ => ()) es rfl x).mp he
    exact Or.inr (by_contra fun h => hr (mem_filter.mpr ⟨mem_univ _,hu,hn,h⟩))

theorem discard_count (z : Draw I K) (es : List (Slot I K W₀)) :
    ((discarded F W₀ W j z es).card:ℝ) ≤
    (offers F W₀ z).unmatched (live F W₀ z) (fun _ => ()) es + (badSet F W j z).card := by
  let S := discarded F W₀ W j z es
  let B := badSet F W j z
  let H := (live F W₀ z).filter fun v => (offers F W₀ z).run (fun _ => ()) es v = none
  have hs : (S \ B).card ≤ H.card := by
    refine card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    obtain ⟨hu,hr,hp⟩ := (mem_filter.mp h₁).2
    have nh : ∀ a, ¬marks z x.1 (foot F a x.2) := by
      intro a ha
      apply hp
      refine ⟨⟨a,ha⟩,fun b hb => ?_⟩
      by_contra! he
      exact h₂ (mem_filter.mpr ⟨mem_univ _,b,hb,or_iff_not_imp_left.mpr he⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      hu,nh⟩,hr⟩
  have he : S.card ≤ H.card + B.card := by
    have hsub : S ⊆ S \ B ∪ B := by
      intro x hx
      by_cases hh : x ∈ B
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hs _))
  change (S.card:ℝ) ≤ (H.card:ℝ) + B.card
  exact_mod_cast he

def discardedMean (s : ℕ) (z : Draw I K) : ℝ :=
  Board.mean univ (s*Fintype.card (Pt I K)) (fun es => ((discarded F W₀ W j z es).card:ℝ))

theorem discard_mean [Nonempty I] (s : ℕ) (z : Draw I K) :
    discardedMean F W₀ W j s z ≤ missed F W₀ s z + (badSet F W j z).card := by
  have hp : 0 < ((univ : Finset (Slot I K W₀)).card:ℝ) := by
    rw [Web.pool_card (Fintype.card K) (target_card W₀)]
    positivity
  unfold discardedMean missed
  apply le_trans (Board.mean_le _ _ _ (discard_count F W₀ W j z))
  have hl := Board.mean_linear (P := (univ : Finset (Slot I K W₀)))
    (s*Fintype.card (Pt I K)) ((offers F W₀ z).unmatched (live F W₀ z) (fun _ => ()))
    (fun _ => ((badSet F W j z).card:ℝ)) 1 1
  simp only [one_mul,Board.mean_constant hp] at hl
  exact hl.le

theorem proposal_loss [Nonempty I] (T s : ℕ)
    (hT : (univ.filter (fun a => F.row a = j)).card = T)
    (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (l : Bool → ℝ) (hl : ∑ u, l u = 1) (q : ℝ) (hq : ∀ b, p b true = q)
    (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u)
    (ξ : ℝ) (hm : ∑ z, law p l z * missed F W₀ s z ≤ ξ * Fintype.card (Pt I K)) :
    ∑ z, law p l z * discardedMean F W₀ W j s z ≤
      Fintype.card (Pt I K) * (ξ + T*q + Fintype.card A*q*(1-(W.card:ℝ)/Fintype.card K)) := by
  apply (sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left
    (discard_mean F W₀ W j s z) (nonnegative p l hn hn' z)).trans
  simp only [mul_add,sum_add_distrib]
  have h := add_le_add hm (proposals_bound p hp l hl q hq hn hn' F W j T hT)
  exact h.trans (le_of_eq (by ring))

end
end AsymmetricCovering.Geometry.First
