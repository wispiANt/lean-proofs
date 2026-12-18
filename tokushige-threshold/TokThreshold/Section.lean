module

public import TokThreshold.Core
public import TokThreshold.Star

@[expose] public section

/-! Adapted from Brace.Section. Retain the full comparison at the other bias
and the lower endpoint forced by a nonempty hole. -/
open Finset EF
namespace TokThreshold
variable {n t : ℕ} {p : ℝ} {A : Family n}

theorem raw (ht : 1 ≤ t) (h : Eligible t A) (up : Increasing A) (hs : Shifted A)
    (ex : ∃ X ∈ A, ∃ Y ∈ A, (X ∩ Y).card = t+1) (hp : 0 < p) (hu : p ≤ 1/2) :
    ∃ B : Family n, Increasing B ∧ Pair 2 B ∧ p^(n-t-1) ≤ μ p B ∧
      μ p A / p^(t+1) ≤ 1 - μ (1-p) B + odds p * (μ p B + t*min (μ p B) (p^2)) := by
  obtain ⟨C,hc,init,he⟩ := tight_core hs ex
  have hc' : 0 < C.card := by omega
  let j := C.max' (card_pos.mp hc')
  have hj : j ∈ C := max'_mem _ _
  let D := sec A C C
  let B (i) := sec A C (C.erase i)
  have rows := tight_rows h hc he
  have hh : p ≤ 1 := by linarith
  refine ⟨B j,sec_up up _ _,hole_pair h up hs hc init hj,?_,?_⟩
  · have ne : ∃ X ∈ A, ¬ C.erase j ⊆ X := by
      by_contra! no
      exact h.2 ⟨C.erase j,by rw [card_erase_of_mem hj,hc]; omega,no⟩
    obtain ⟨X,hx,hn⟩ := ne
    obtain ⟨i,hi,hix⟩ := not_subset.mp hn
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have lt : i < j := lt_of_le_of_ne (le_max' _ _ hi) ne
    have sub : (univ.filter fun Y : PointSet n => Cᶜ ⊆ Y) ⊆ B j := by
      intro Y hy
      apply nested hs hi hj lt
      apply mem_sec.mpr
      apply up _ hx
      intro z hz
      by_cases hzC : z ∈ C
      · exact mem_union.mpr (.inl (mem_erase.mpr ⟨fun e => hix (e ▸ hz), hzC⟩))
      exact mem_union.mpr (.inr (mem_sdiff.mpr
        ⟨(mem_filter.mp hy).2 (mem_compl.mpr hzC),hzC⟩))
    refine le_trans (le_of_eq ?_) (mu_mono hp.le hh sub)
    unfold μ
    symm
    simpa [card_compl,hc,show n-(t+1) = n-t-1 by omega, show p+(1-p)=1 by ring] using
      aboveSum p (1-p) Cᶜ univ (subset_univ _)
  · have dis : Disjoint D (dual (B j)) := by
      apply disjoint_left.mpr
      intro X hx hd
      obtain ⟨a,ha⟩ := meet h hc hj hx (mem_dual.mp hd)
      simp at ha
    have d : μ p D ≤ 1 - μ (1-p) (B j) := by
      rw [le_sub_iff_add_le,← dual_mass,μ,μ,← sum_union dis]
      exact (mu_mono hp.le hh (subset_univ _)).trans_eq (mass_one n p)
    have earlier (i) (hi : i ∈ C.erase j) : μ p (B i) ≤ min (μ p (B j)) (p^2) := by
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      have lt : i < j := lt_of_le_of_ne (le_max' _ _ hi) ne
      exact le_min (mu_mono hp.le hh (nested hs hi hj lt)) (star_two hp hu
        (hole_triple ht h hs hc init hi hj lt))
    have sum : ∑ i ∈ C.erase j, μ p (B i) ≤ (t:ℝ)*min (μ p (B j)) (p^2) := by
      have e : (C.erase j).card = t := by rw [card_erase_of_mem hj,hc]; omega
      simpa only [sum_const,nsmul_eq_mul,e] using sum_le_sum earlier
    rw [← hc,hole_split hc' rows hp,← add_sum_erase _ _ hj]
    exact add_le_add d (mul_le_mul_of_nonneg_left (add_le_add_right sum _)
      (div_nonneg (sub_nonneg.mpr hh) hp.le))

theorem sectionBound : SectionBound := by
  intro n t ht A h up hs ex p hp hu
  obtain ⟨B,inc,pair,_,le⟩ := raw ht h up hs ex hp hu
  refine ⟨μ p B,mu_nonneg hp.le (by linarith) B,le.trans ?_⟩
  have hf := reflection n 2 B inc pair p hp hu
  unfold odds
  linarith
end TokThreshold
