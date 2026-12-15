module

public import Brualdi.Transfer.Bounds
public import Brualdi.Transfer.Project
public import Brualdi.Transfer.Mass
public import Brualdi.Transfer.Supply
public import Brualdi.Transfer.Off
public import Brualdi.Transfer.Assign
public import Brualdi.Transfer.Lift

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

/-- Round any unit-capacity fractional packing of a bipartite orientation.
Positive and negative column neighborhoods need not have the same size.
Every output member is a simple directed cycle, identified by its arc set. -/
theorem round_cycle_packing (hc : 0 < c) (P N : Fin c → Finset (Fin r))
    (hdis : ∀ x, Disjoint (P x) (N x))
    (U : Finset (Fin r)) (hU : ∀ x, P x ⊆ U ∧ N x ⊆ U)
    (w : ↥(cycleFamily P N) → ℝ) (hw : ∀ Z, 0 ≤ w Z)
    (hcap : ∀ e, (∑ Z, if e ∈ Z.val then w Z else 0) ≤ 1) :
    ∃ Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      Z ⊆ cycleFamily P N ∧
      (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      (∑ U, w U) - Real.sqrt ((U.card : ℝ) * (U.card - 1 : ℝ) *
        ((∑ x, ((P x).card + (N x).card) : ℕ) : ℝ)) / 2 ≤ Z.card := by
  classical
  choose req f hwalk hedge hinj using project_cycle P N hdis
  obtain ⟨M, ha, hrow, hcol, hs, he⟩ :=
    projected_mass P N w hw hcap req f hedge hinj
  obtain ⟨p, hp, hn, hm, hv⟩ := choose_supply P N M ha hrow hcol hs
  let D := U.offDiag
  have hd : ∀ i, req i ⊆ D := by
    intro i a h
    have h₁ : a.1 ∈ P (f i a) := arc_of_cycle_member i (hedge i a h).1
    have h₂ : a.2 ∈ N (f i a) := arc_of_cycle_member i (hedge i a h).2
    refine mem_offDiag.mpr ⟨(hU _).1 h₁, (hU _).2 h₂, ?_⟩
    exact fun eq => disjoint_left.mp (hdis _) h₁ (eq.symm ▸ h₂)
  have heq (a : Fin r × Fin r) :
      (∑ i, if a ∈ req i then w i else 0) = ∑ x, ∑ o, if a ∈ o then p x o else 0 := by
    rw [he]
    exact sum_congr rfl fun x _ => (hm x a).symm
  obtain ⟨S, g, hg, hloss⟩ :=
    choose_on (Ω := fun _ : Fin c => Finset (Fin r × Fin r)) req w p (fun _ o => o)
      (fun i => ⟨hw i, cycle_weight_le_one P N w hw hcap i⟩) hp hn heq D hd
  obtain ⟨T, F, ht, harc, hu⟩ := assign_requests hc P N req S g (fun x => hv x _ (hg x))
  obtain ⟨Z, hZ, hz, hzcard⟩ := lift_requests P N req T F hwalk harc hu
  refine ⟨Z, hZ, hz, le_trans ?_ ((hloss.trans ht).trans (Nat.cast_le.mpr hzcard))⟩
  have hD : (D.card : ℝ) = (U.card : ℝ) * (U.card - 1 : ℝ) := by
    simp only [D, offDiag_card]
    rw [Nat.cast_sub (by nlinarith : U.card ≤ U.card * U.card), Nat.cast_mul]
    ring
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [← hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [he]
  exact passage_mass_le P N M hrow hcol hs

end BipartiteFeedback
