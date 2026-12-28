module

public import FixedProof.LocationScores
public import FixedProof.NormalizedScores
public import FixedProof.Locate.NbdMean

@[expose] public section

open Finset

namespace Last

/-- Use the full location theorem to construct the bounded, centred score
of Lemma 61 at all allowed nearby widths. -/
theorem normalized_location_scores {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C T γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
        let a := Locate.dir x.d (ind x.F)
        let c := normalizedScore m a
        let Δ := lin a (inside x.n m)ᶜ / (x.n - m : ℕ) - lin a (inside x.n m) / (m : ℝ)
        (1 / 2 ≤ Δ * √(m : ℝ) ∧ Δ * √(m : ℝ) ≤ 4) ∧
        (∀ i, |c i| ≤ C) ∧ Centred m c ∧ MonoSides m c ∧
        (∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1) ∧
        (∀ i : Fin x.n, (if i.val < m then c i else -c i) ≤ 1) := by
  obtain ⟨C, T, γ, hC, hγ, loc⟩ := location_at_cut hr hξ0 hξ1
    (ε := 1 / 2) (by norm_num)
  refine ⟨8 * C, T, γ, by positivity, hγ, ?_⟩
  intro x K₀ m K η hT hlog hw hn hη cut
  obtain ⟨hcoord, _, _, near⟩ := loc x K₀ m K η hT hlog hw hn hη cut
  let a := Locate.dir x.d (ind x.F)
  have hmn : m < x.n := by have := cut.N0; omega
  have ha : ∑ i, a i = 0 := by
    unfold a Locate.dir
    rw [← sum_div, Locate.sum_cen _ x.n_pos, zero_div]
  have outside : m ≤ 2 * (x.n - m) := by
    have hN := cut.hN
    have half : (1 / 2 : ℝ) * m ≤ (1 - η) * m :=
      mul_le_mul_of_nonneg_right (by linarith only [cut.η1]) cut.m0'.le
    have N : (m : ℝ) ≤ 2 * ((x.n : ℝ) - m) := by linarith only [hN, half]
    rw [← Nat.cast_sub hmn.le] at N
    exact_mod_cast N
  have scale := scale_of_location_contrast cut.m0 hmn outside ha near
  let Δ := lin a (inside x.n m)ᶜ / (x.n - m : ℕ) - lin a (inside x.n m) / (m : ℝ)
  have Δ0 : 0 < Δ := by
    have h := scale.1
    change 1 / 2 ≤ Δ * √(m : ℝ) at h
    exact pos_of_mul_pos_left (by linarith only [h]) (Real.sqrt_nonneg _)
  have mono : Monotone a := fun i j hij =>
    div_le_div_of_nonneg_right (Locate.cen_mono x.shifted hij) (Locate.knorm_nonneg _)
  have P0 := Real.sqrt_pos.mpr cut.m0'
  have w0 := x.w_pos
  have Pmax : √(m : ℝ) ≤ 2 * √x.w := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt w0.le]
    linarith only [(range_two_width cut).2, w0]
  have coord : ∀ i, |a i| ≤ (2 * C) / √(m : ℝ) := by
    intro i
    refine (hcoord i).trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr w0) P0]
    linarith only [mul_le_mul_of_nonneg_left Pmax hC.le]
  obtain ⟨cen, mon, cross, upper⟩ := normalized_score_geometry cut.m0 hmn mono Δ0
  refine ⟨scale, fun i => ?_, cen, mon, cross, upper⟩
  have bound := normalized_score_bound cut.m0 hmn coord scale.1 i
  linarith only [bound]

end Last
