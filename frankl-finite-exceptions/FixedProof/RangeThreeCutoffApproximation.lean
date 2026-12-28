module

public import FixedProof.RangeThreeCutoffMoments
public import FixedProof.ModifiedCutoffScale

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1700000 in
/-- The mean-square approximation of the modified cutoff by the central
score in Lemma 62(b), under the actual range III location hypotheses. -/
theorem range_three_modified_score_approximation {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ δ₁ > 0, ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
      ∀ δ ε : ℝ, 0 < δ → 4 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < ε →
      ∃ T γ : ℝ, 0 < γ ∧ ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
        let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
        let c := normalizedScore m (Locate.dir x.d (ind x.F))
        ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
          let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
          let S : ℝ := transition r m x.d K x.F δ₀
          avg x.n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m x.d σ K)) ^ 2) ≤ ε * S ^ 2 := by
  let b : ℝ := ((r - 1 : ℕ) : ℝ)
  have b2 : 2 ≤ b := by dsimp [b]; exact_mod_cast (show 2 ≤ r - 1 by omega)
  have b0 : 0 < b := by linarith
  obtain ⟨C, δc, C0, δc0, loc⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨M, δm, M0, δm0, moments⟩ := range_three_cutoff_moments hr hξ0 hξ1 3
  obtain ⟨δo, δo0, Mo⟩ := Cut.moments hr
  obtain ⟨N, N0, old⟩ := Mo (2 * b) (by linarith) 3
  let M₀ := max M N
  have M₀0 : 0 < M₀ := M0.trans_le (le_max_left _ _)
  obtain ⟨γf, γf0, geometry⟩ := long_clip_at_cut hr
  obtain ⟨Th, drift⟩ := range_three_scales hr hξ0 (ε := 1) one_pos
  obtain ⟨_, Td, γd, _, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  refine ⟨min δc (min δm δo), lt_min δc0 (lt_min δm0 δo0), ?_⟩
  intro δ₀ δ0 hδ δ ε δpos δcap ε0
  let e := √(ε / 16)
  have e0 : 0 < e := by dsimp [e]; positivity
  obtain ⟨Tc, γc, γc0, norms⟩ := loc δ₀ δ0 (hδ.trans (min_le_left _ _)) e e0
  obtain ⟨Tm, γm, γm0, modMoment⟩ :=
    moments δ₀ δ0 ((hδ.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨_, γo, _, γo0, oldMoment⟩ :=
    old δ₀ δ0 ((hδ.trans (min_le_right _ _)).trans (min_le_right _ _))
  have δ1 : δ ≤ 1 := by
    have r' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith only [δcap, mul_nonneg (show 0 ≤ 4 * ((r : ℝ) - 1) - 1 by linarith) δpos.le]
  obtain ⟨γe, γe0, transfer⟩ := score_clip_l2_small hr δ0 δpos δ1 C0.le M₀0.le
    (show 0 < ε / 4 by positivity)
  obtain ⟨γs, γs0, transSpec⟩ := Cut.trans_spec hr δ0 (κ := 1) one_pos le_rfl
  let γ := min (min γc γm) (min (min γo γe) (min γf γs))
  refine ⟨max (max (max Tc Tm) Th) Td, min γ γd,
    lt_min (lt_min (lt_min γc0 γm0) (lt_min (lt_min γo0 γe0) (lt_min γf0 γs0))) γd0, ?_⟩
  intro x K₀ m K η hT hlog hw hn hη cut L c cross f S
  have hcT := (le_max_right _ _).trans hT
  have hcη := hη.trans (min_le_right _ _)
  have hT := (le_max_left _ _).trans hT
  have hη := hη.trans (min_le_left _ _)
  have Tl := (le_max_left _ _).trans hT
  have ηl := hη.trans (min_le_left _ _)
  have ηr := hη.trans (min_le_right _ _)
  have hηo := (ηr.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hηe := (ηr.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hηf := (ηr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηs := (ηr.trans (min_le_right _ _)).trans (min_le_right _ _)
  let P := √(m : ℝ)
  let L₀ := ⌊P⌋₊
  let U := fun σ => (cutoff r m x.d K L₀ x.F σ : ℝ)
  let V := fun σ => lin c (chain m x.d σ K)
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have P0 : 0 < P := cut.P0
  have ⟨L01, frame, _, _⟩ := geometry cut hηf
  have hh := (drift x.toData ((le_max_right _ _).trans hT) hlog cut).2
  have ⟨S1, _, hscale, _⟩ := transSpec cut hηs
  have Sfit : transition r m x.d K x.F δ₀ ≤ L₀ := by
    apply (Nat.le_floor_iff P0.le).mpr
    have h := (mul_le_mul_of_nonneg_left cut.P_le_HH S0).trans hscale
    change S * (1 / P) ≤ 1 at h
    rw [mul_one_div, div_le_one P0] at h
    exact h
  have Lmax : ((r - 1) * L₀ : ℕ) * HH x.h m ≤ 2 * b := by
    rw [Nat.cast_mul]
    change b * (L₀ : ℝ) * HH x.h m ≤ _
    have cap : P * HH x.h m ≤ 2 := by
      change P * (x.h + 1 / P) ≤ 2
      rw [mul_add, mul_one_div, div_self P0.ne', mul_comm P x.h]
      linarith only [hh]
    calc
      _ ≤ b * P * HH x.h m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le P0.le) b0.le) cut.HH0.le
      _ = b * (P * HH x.h m) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left cap b0.le]
  have old4 : avg x.n m (fun σ => U σ ^ 4) ≤ M₀ * S ^ 4 := by
    have h := (oldMoment cut hηo L₀ Sfit Lmax).1
    have abs4 (y : ℝ) : |y| ^ 4 = y ^ 4 := (Even.pow_abs (by decide : Even 4) _)
    simp only [Nat.reduceAdd, abs4] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have new4 : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ M₀ * S ^ 4 := by
    have h := (modMoment x K₀ m K η ((le_max_right _ _).trans Tl) hlog hw hn
      (ηl.trans (min_le_right _ _)) cut δ δpos.le δcap cross).1
    have abs4 (y : ℝ) : |y| ^ 4 = y ^ 4 := (Even.pow_abs (by decide : Even 4) _)
    simp only [Nat.reduceAdd, abs4] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have locResult := norms x K₀ m K η ((le_max_left _ _).trans Tl) hlog hw hn
    (ηl.trans (min_le_left _ _)) cut
  have hc : Centred m c :=
    (direction x K₀ m K η hcT hlog hw hn hcη cut).2.2.1
  have close := transfer cut hηe frame L01 hc cross locResult.1 new4 old4
  have approx : avg x.n m (fun σ => (U σ - V σ) ^ 2) ≤ (ε / 4) * S ^ 2 := by
    have h := locResult.2.2
    change avg x.n m (fun σ => (U σ - V σ) ^ 2) ≤ 4 * e ^ 2 * S ^ 2 at h
    simpa only [e, Real.sq_sqrt (show 0 ≤ ε / 16 by positivity),
      show 4 * (ε / 16) = ε / 4 by ring] using h
  calc
    _ ≤ avg x.n m (fun σ => 2 * ((f.cut σ : ℝ) - U σ) ^ 2 + 2 * (U σ - V σ) ^ 2) := by
      apply avg_mono
      intro σ _
      change ((f.cut σ : ℝ) - V σ) ^ 2 ≤ _
      nlinarith only [sq_nonneg ((f.cut σ : ℝ) - 2 * U σ + V σ)]
    _ ≤ _ := by
      rw [avg_add, avg_mul, avg_mul]
      linarith only [close, approx]

end Last
