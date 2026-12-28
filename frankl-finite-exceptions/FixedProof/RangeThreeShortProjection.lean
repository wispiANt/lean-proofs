module

public import FixedProof.LocationCutoffProjection
public import FixedProof.ProjectionTransfer
public import FixedProof.ShortWindow
public import FixedProof.Last.Moments

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1500000 in
/-- The score vector of Lemma 61 is also close to the original-family
projection on a clip whose length satisfies both conditions in Step. -/
theorem range_three_short_projection {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ (ε : ℝ) (D : ℕ), 0 < ε →
    ∃ T γ : ℝ, 0 < γ ∧
    ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
      Cut r x.n x.t x.u x.d m K x.h η x.F →
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      normSq c ≤ C * S ^ 2 ∧
      ∃ J : ℕ, D * transition r m x.d K x.F δ₀ ≤ J ∧
        (((r - 1) * J : ℕ) : ℝ) * HH x.h m ≤ 1 ∧
        normSq (fun i => proj m (fun σ => (cutoff r m x.d K J x.F σ : ℝ)) (start x.n m x.d K) i - c i) ≤
          ε * S ^ 2 := by
  let b : ℝ := ((r - 1 : ℕ) : ℝ)
  have b2 : 2 ≤ b := by dsimp [b]; exact_mod_cast (show 2 ≤ r - 1 by omega)
  have b0 : 0 < b := by linarith
  let ρ := v r / 2
  have ρ0 : 0 < ρ := by dsimp [ρ]; have := v_pos (show (3 : ℝ) ≤ r by exact_mod_cast hr); positivity
  obtain ⟨C, δp, C0, δp0, projData⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨δm, δm0, moments⟩ := Cut.moments hr
  obtain ⟨M, M0, mom⟩ := moments (2 * b) (by linarith) 3
  obtain ⟨Ts, scale⟩ := range_three_scales hr hξ0 (ε := 1) one_pos
  refine ⟨C ^ 2, min δp δm, by positivity, lt_min δp0 δm0, ?_⟩
  intro δ₀ δ00 δsmall ε D ε0
  obtain ⟨Tp, γp, γp0, norm⟩ := projData δ₀ δ00 (δsmall.trans (min_le_left _ _))
    (√(ε / 4)) (by positivity)
  obtain ⟨_, γm, _, γm0, moment⟩ := mom δ₀ δ00 (δsmall.trans (min_le_right _ _))
  let κ := min (min 1 (1 / (4 * b * ((D : ℝ) + 1)))) (ρ * ε / (4 * M * (4 * b) ^ 2))
  have κ0 : 0 < κ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have κ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨γs, γs0, small⟩ := Cut.trans_spec hr δ00 κ0 κ1
  let γ := min (min γp γm) (min γs (min (1 / (4 * b)) (ρ / 8)))
  refine ⟨max Tp Ts, γ, lt_min (lt_min γp0 γm0) (lt_min γs0 (lt_min (by positivity) (by positivity))), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut S c
  let P := √(m : ℝ)
  let F := x.F
  let L := ⌊P⌋₊
  have P0 : 0 < P := cut.P0
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have ηl := hη.trans (min_le_left _ _)
  have ηr := hη.trans (min_le_right _ _)
  have ⟨normc, projNear, _⟩ := norm x K₀ m K η ((le_max_left _ _).trans ht) hlog hw hn
    (ηl.trans (min_le_left _ _)) cut
  have nrm : normSq c ≤ C ^ 2 * S ^ 2 := by
    have sq := (Real.sqrt_le_left (show 0 ≤ C * S by positivity)).mp normc
    rwa [mul_pow] at sq
  refine ⟨nrm, ?_⟩
  have hP := (scale x.toData ((le_max_right _ _).trans ht) hlog cut).2
  have big : 4 * b ≤ P := le_of_one_div_le_one_div P0
    (cut.P_inv_le.trans ((ηr.trans (min_le_right _ _)).trans (min_le_left _ _)))
  obtain ⟨s1, _, sHH, _⟩ := small cut (ηr.trans (min_le_left _ _))
  have SP : S ≤ κ * P := by
    have z := (mul_le_mul_of_nonneg_left cut.P_le_HH (show 0 ≤ S by positivity)).trans sHH
    change S * (1 / P) ≤ κ at z
    rwa [mul_one_div, div_le_iff₀ P0] at z
  have sL : transition r m x.d K F δ₀ ≤ L := by
    have z : S ≤ P := SP.trans (mul_le_of_le_one_left P0.le κ1)
    exact (Nat.le_floor_iff P0.le).mpr z
  have ds : 4 * b * (D * transition r m x.d K F δ₀ : ℕ) ≤ P := by
    have k := κ1
    have kD := (le_div_iff₀ (show 0 < 4 * b * ((D : ℝ) + 1) by positivity)).mp
      ((min_le_left _ _).trans (min_le_right _ _) : κ ≤ 1 / (4 * b * ((D : ℝ) + 1)))
    have kD' : κ * (4 * b * (D : ℝ)) ≤ 1 := by nlinarith only [kD, mul_nonneg κ0.le b0.le]
    push_cast
    change 4 * b * ((D : ℝ) * S) ≤ P
    nlinarith only [mul_le_mul_of_nonneg_left SP (show 0 ≤ 4 * b * (D : ℝ) by positivity),
      mul_le_mul_of_nonneg_right kD' P0.le]
  obtain ⟨J, J0, Jmin, Jmax, Jsize, JH⟩ := short_window (r := r) hr x.h_pos.le hP big ds
  have hηv : 8 * η ≤ ρ := by
    have t := (ηr.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [t]
  have ⟨iv, ov⟩ := cut.central_variances
  have iρ : ρ ≤ vfac m (start x.n m x.d K ∩ inside x.n m).card := by
    have v := (abs_le.mp iv).1
    dsimp [ρ] at *
    linarith only [v, hηv]
  have oρ : ρ ≤ vfac (x.n - m) (start x.n m x.d K \ inside x.n m).card := by
    have v := (abs_le.mp ov).1
    dsimp [ρ] at *
    linarith only [v, hηv]
  obtain ⟨m1, n1, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have Lh : (((r - 1) * L : ℕ) : ℝ) * HH x.h m ≤ 2 * b := by
    have Lmax : (L : ℝ) ≤ P := Nat.floor_le P0.le
    rw [Nat.cast_mul]
    change b * (L : ℝ) * (x.h + 1 / P) ≤ _
    calc
      _ ≤ b * P * (x.h + 1 / P) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Lmax b0.le) (add_nonneg x.h_pos.le (one_div_nonneg.mpr P0.le))
      _ = b * (x.h * P + 1) := by field_simp [P0.ne']
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hP b0.le]
  let T₀ := fun σ : Equiv.Perm (Fin x.n) => (cutoff r m x.d K L F σ : ℝ)
  let T₁ := fun σ : Equiv.Perm (Fin x.n) => (cutoff r m x.d K J F σ : ℝ)
  let p := proj m T₀ (start x.n m x.d K)
  let u := proj m T₁ (start x.n m x.d K)
  have mod4 : avg x.n m (fun σ => T₀ σ ^ 4) ≤ M * S ^ 4 := by
    have z := (moment cut (ηl.trans (min_le_right _ _)) L sL Lh).1
    simpa only [show (3 : ℕ) + 1 = 4 by decide, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from
      fun x => by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]] using z
  have transfer := projection_cutoff_shorten cut m1 n1 J0 Jmax ρ0 iρ oρ
  change ρ * normSq (fun i => p i - u i) ≤ avg x.n m (fun σ => T₀ σ ^ 4 / (J : ℝ) ^ 2) at transfer
  have J0' : 0 < (J : ℝ) := by exact_mod_cast J0
  have JW := (div_le_iff₀ (show 0 < 4 * b by positivity)).mp Jsize
  have Jsq : (m : ℝ) ≤ (4 * b) ^ 2 * (J : ℝ) ^ 2 := by
    have w := pow_le_pow_left₀ P0.le JW 2
    rwa [P2, mul_pow, mul_comm] at w
  have q : M * (4 * b) ^ 2 * κ ≤ ρ * (ε / 4) := by
    have f := (le_div_iff₀ (show 0 < 4 * M * (4 * b) ^ 2 by positivity)).mp (min_le_right _ _ : κ ≤ _)
    nlinarith only [f]
  have md : M * S ^ 2 ≤ ρ * (ε / 4) * (J : ℝ) ^ 2 := by
    have s0 : 0 ≤ S := by positivity
    have s_sq := pow_le_pow_left₀ s0 SP 2
    rw [mul_pow, P2] at s_sq
    have kk := mul_le_of_le_one_left κ0.le κ1
    have s2 : S ^ 2 ≤ κ * m := s_sq.trans (mul_le_mul_of_nonneg_right (by simpa only [sq] using kk) cut.m0'.le)
    have kJ := mul_le_mul_of_nonneg_left Jsq (show 0 ≤ M * κ by positivity)
    have F1 := mul_le_mul_of_nonneg_right q (sq_nonneg (J : ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left s2 M0.le, kJ, F1]
  have pu : normSq (fun i => p i - u i) ≤ ε / 4 * S ^ 2 := by
    refine le_of_mul_le_mul_left (transfer.trans ?_) ρ0
    have divAvg : avg x.n m (fun σ => T₀ σ ^ 4 / (J : ℝ) ^ 2) =
        avg x.n m (fun σ => T₀ σ ^ 4) / (J : ℝ) ^ 2 := by
      simp only [div_eq_mul_inv, mul_comm _ (((J : ℝ) ^ 2)⁻¹), avg_mul]
    rw [divAvg, div_le_iff₀ (sq_pos_of_pos J0')]
    exact mod4.trans (by nlinarith only [mul_le_mul_of_nonneg_right md (sq_nonneg S)])
  have pc : normSq (fun i => p i - c i) ≤ ε / 4 * S ^ 2 := by
    have z := (Real.sqrt_le_left (show 0 ≤ √(ε / 4) * S by positivity)).mp projNear
    rwa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ε / 4)] at z
  have together : normSq (fun i => u i - c i) ≤
      2 * normSq (fun i => p i - u i) + 2 * normSq (fun i => p i - c i) := by
    unfold normSq
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (p i - u i + (p i - c i))]
  exact ⟨J, Jmin, JH, together.trans (by linarith only [pu, pc])⟩

end Last
