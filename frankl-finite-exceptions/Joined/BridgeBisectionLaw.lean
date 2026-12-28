module

public import Mathlib.Data.Fin.Embedding
public import Joined.BridgeBuild

@[expose] public section

/-! The distribution and measurability of every recursive split. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Diffuse

theorem split_count_law_atom {l h s : ℕ} (hs : s ≤ l) (y : ℕ) :
    (splitCountLaw l h s).real {y} = splitAtom l s h y := by
  let L := (univ : Finset (Fin l)).filter (fun i => i.val < s)
  let R := (univ : Finset (Fin l)) \ L
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 hi
  have hU : L ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have hL : L.card = s := by
    have he : L = (univ : Finset (Fin s)).map (Fin.castLEEmb hs) := by
      ext i
      simp only [L, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
      · rintro ⟨x,rfl⟩
        exact x.isLt
    rw [he, Finset.card_map, card_univ, Fintype.card_fin]
  have hsum : L.card + R.card = l := by
    rw [← card_union_of_disjoint hLR, hU, card_univ, Fintype.card_fin]
  have hcount (X : Finset (Fin l)) : (X ∩ L).card = countPrefix X s := by
    congr 1
    ext i
    simp [L]
  have h := split_count_mass L R hLR h y
  rw [hsum,hL,hU] at h
  simp only [hcount] at h
  exact h

theorem splitChildCount_cdf_measurable (l h : ℕ) : Measurable (splitChildCount l h) := by
  let F (n : ℕ) := (splitCountLaw l h (l/2)).real (Set.Iic n)
  let H (z : ℝ) := cdf (gaussianReal 0 1) z
  have hF (i : ℕ) : MeasurableSet {z | H z ≤ F i} :=
    measurableSet_le (cdf _).mono.measurable measurable_const
  refine measurable_of_Iic fun a => ?_
  have he : splitChildCount l h ⁻¹' Set.Iic a =
      (⋃ i ∈ Set.Iic a, {z | H z ≤ F i}) ∪ (⋂ i, {z | H z ≤ F i}ᶜ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, exists_prop]
    by_cases hl : ∃ i, H z ≤ F i
    · constructor
      · intro h
        exact Or.inl ⟨_,h,Nat.sInf_mem (s := {i | H z ≤ F i}) hl⟩
      · rintro (⟨i, hi, h⟩ | h)
        · exact (Nat.sInf_le h).trans hi
        · obtain ⟨i,hi⟩ := hl
          exact absurd hi (h i)
    · have hx : {i | H z ≤ F i} = ∅ := by
        ext i
        simpa using not_exists.mp hl i
      have hz : splitChildCount l h z = 0 := by
        change sInf {i | H z ≤ F i} = 0
        rw [hx, Nat.sInf_empty]
      rw [hz]
      exact ⟨fun _ => Or.inr (not_exists.mp hl), fun _ => Nat.zero_le _⟩
  rw [he]
  exact (MeasurableSet.biUnion (Set.to_countable _) fun i _ => hF i).union
    (MeasurableSet.iInter fun i => (hF i).compl)

theorem splitChildCount_atom {l k : ℕ} (hk : k ≤ l) (y : ℕ) :
    gaussianReal 0 1 {z | splitChildCount l k z = y} = ENNReal.ofReal (splitAtom l (l/2) k y) := by
  have : IsProbabilityMeasure (splitCountLaw l k (l/2)) := split_count_law_prob hk _
  have hp := gaussianNatQuantile_measurePreserving (splitCountLaw l k (l/2))
  have he := Measure.map_apply (μ := gaussianReal 0 1) hp.measurable (measurableSet_singleton y)
  rw [hp.map_eq] at he
  rw [← split_count_law_atom (Nat.div_le_self l 2), ofReal_measureReal, he]
  rfl

/-- Independent Gaussian coordinates give measurable recursively
selected rows. -/
theorem measurable_bridgeBuild (l : ℕ) : ∀ α k : ℕ,
    Measurable (bridgeBuild l α k) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k
    by_cases h₁ : l ≤ 1
    · have he : bridgeBuild l α k = (fun _ => if k = 0 then ∅ else Ico α (α+l)) := by
        funext w
        rw [bridgeBuild, ite_eq_left h₁]
      rw [he]
      exact measurable_const
    let q (w : ℕ → ℝ) := splitChildCount l k (w (α+l/2))
    have hq : Measurable q := (splitChildCount_cdf_measurable l k).comp (measurable_pi_apply _)
    have hpair : Measurable fun w => (q w,w) := hq.prodMk measurable_id
    have hleft : Measurable fun p : ℕ × (ℕ → ℝ) => bridgeBuild (l/2) α p.1 p.2 :=
      measurable_from_prod_countable_right fun q => ih _ (by omega) _ q
    have hright : Measurable fun p : ℕ × (ℕ → ℝ) =>
        bridgeBuild (l-l/2) (α+l/2) (k-p.1) p.2 :=
      measurable_from_prod_countable_right fun q => ih _ (by omega) _ (k-q)
    have hunion : Measurable fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2 := Measurable.of_discrete
    convert hunion.comp ((hleft.comp hpair).prodMk (hright.comp hpair)) using 1
    funext w
    rw [bridgeBuild, ite_eq_right h₁]
    rfl

end Diffuse
