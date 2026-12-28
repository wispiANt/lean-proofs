module

public import FixedProof.CutoffCentralData
public import FixedProof.CutoffCovarianceSmall
public import FixedProof.CutoffProjectionNorm
public import FixedProof.LocationNormalize
public import FixedProof.LocationPrefactor

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 2200000 in
/-- The normalized direction from Theorem 56 is within an arbitrarily
small multiple of the transition width of the Lemma 30 projection, on
the original square-root clip. The cutoff itself is also close to the
normalized score in mean square on the central chain layer. -/
theorem location_cutoff_projection {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε →
      ∃ T γ : ℝ, 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
        let L := ⌊√(m : ℝ)⌋₊
        let S : ℝ := transition r m x.d K x.F δ₀
        let T₀ := fun σ => (cutoff r m x.d K L x.F σ : ℝ)
        let c := normalizedScore m (Locate.dir x.d (ind x.F))
        √(normSq c) ≤ C * S ∧
        √(normSq (fun i => proj m T₀ (start x.n m x.d K) i - c i)) ≤ ε * S ∧
        avg x.n m (fun σ => (T₀ σ - lin c (chain m x.d σ K)) ^ 2) ≤ 4 * ε ^ 2 * S ^ 2 := by
  let b : ℝ := ((r - 1 : ℕ) : ℝ)
  have b2 : 2 ≤ b := by dsimp [b]; exact_mod_cast (show 2 ≤ r - 1 by omega)
  have b0 : 0 < b := by linarith
  have A1 : 1 ≤ 2 * b := by linarith
  obtain ⟨Ta, γa, a, γa0, a0, atom⟩ := original_cut_atom_lower hr hξ0
  obtain ⟨δc, δc0, covariance⟩ := original_cutoff_covariance_small hr a0
  obtain ⟨δm, δm0, moments⟩ := Cut.moments hr
  obtain ⟨M, M0, moment⟩ := moments (2 * b) A1 1
  obtain ⟨δp, δp0, predict⟩ := Cut.predict hr
  obtain ⟨_, _, pred⟩ := predict (2 * b) A1
  obtain ⟨_, Td, γd, _, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  let ρ := v r / 2
  have ρ0 : 0 < ρ := div_pos (v_ge hr) (by norm_num)
  let C := (√M + 1) / ρ
  have C0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C, min δc (min δm δp), C0, lt_min δc0 (lt_min δm0 δp0), ?_⟩
  intro δ₀ δ0 hδ ε ε0
  let e := min 1 (ε * ρ / 2)
  let θ := min ρ (ε * ρ / (6 * C))
  have e0 : 0 < e := lt_min one_pos (by positivity)
  have θ0 : 0 < θ := lt_min ρ0 (by positivity)
  obtain ⟨γc, γc0, cov⟩ := covariance δ₀ δ0 (hδ.trans (min_le_left _ _)) e e0
  obtain ⟨_, γm, _, γm0, mom⟩ := moment δ₀ δ0
    ((hδ.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨D, γp, D1, γp0, pr⟩ := pred δ₀ δ0
    ((hδ.trans (min_le_right _ _)).trans (min_le_right _ _)) (ε ^ 2) (sq_pos_of_pos ε0)
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let κ := min 1 (1 / (D : ℝ))
  have κ0 : 0 < κ := lt_min one_pos (by positivity)
  obtain ⟨γs, γs0, trans⟩ := Cut.trans_spec hr δ0 κ0 (min_le_left _ _)
  obtain ⟨Tk, γk, γk0, prefactor⟩ := location_projection_prefactor hr hξ0 hξ1 θ0
  let γ := min (min γa γd) (min γk (min (θ / 8) (min γs (min γm (min γp γc)))))
  have γ0 : 0 < γ := lt_min (lt_min γa0 γd0)
    (lt_min γk0 (lt_min (by positivity) (lt_min γs0 (lt_min γm0 (lt_min γp0 γc0)))))
  refine ⟨max (max Ta Td) Tk, γ, γ0, ?_⟩
  intro x K₀ m K η hT hlog hwidth hn hη cut
  have ηad := hη.trans (min_le_left _ _)
  have ηa := ηad.trans (min_le_left _ _)
  have ηd := ηad.trans (min_le_right _ _)
  have ηrest := hη.trans (min_le_right _ _)
  have ηk := ηrest.trans (min_le_left _ _)
  have ηrest := ηrest.trans (min_le_right _ _)
  have ηθ : η ≤ θ / 8 := ηrest.trans (min_le_left _ _)
  have ηrest := ηrest.trans (min_le_right _ _)
  have ηs := ηrest.trans (min_le_left _ _)
  have ηrest := ηrest.trans (min_le_right _ _)
  have ηm := ηrest.trans (min_le_left _ _)
  have ηrest := ηrest.trans (min_le_right _ _)
  have ηp := ηrest.trans (min_le_left _ _)
  have ηc := ηrest.trans (min_le_right _ _)
  obtain ⟨hP, hW⟩ := atom x m K η ((le_max_left _ _).trans ((le_max_left _ _).trans hT)) hlog ηa cut
  let P := √(m : ℝ)
  let L := ⌊P⌋₊
  let S : ℝ := transition r m x.d K x.F δ₀
  let T₀ : Equiv.Perm (Fin x.n) → ℝ := fun σ => cutoff r m x.d K L x.F σ
  let f := Locate.dir x.d (ind x.F)
  let c := normalizedScore m f
  let Δ := lin f (inside x.n m)ᶜ / (x.n - m : ℕ) - lin f (inside x.n m) / (m : ℝ)
  let k := Locate.knorm x.d (ind x.F) * Δ / weight x.n x.d m K
  have P0 : 0 < P := cut.P0
  have ⟨S1, _, hscale, _⟩ := trans cut ηs
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have Lmin : D * transition r m x.d K x.F δ₀ ≤ L := by
    apply (Nat.le_floor_iff P0.le).mpr
    have down : S * (1 / P) ≤ 1 / (D : ℝ) :=
      ((mul_le_mul_of_nonneg_left cut.P_le_HH S0).trans hscale).trans (min_le_right _ _)
    rw [mul_one_div, div_le_div_iff₀ P0 D0, one_mul] at down
    rw [Nat.cast_mul, mul_comm]
    exact down
  have Smin := (Nat.le_mul_of_pos_left (transition r m x.d K x.F δ₀) (by omega : 0 < D)).trans Lmin
  have Lmax : ((r - 1) * L : ℕ) * HH x.h m ≤ 2 * b := by
    rw [Nat.cast_mul]
    change b * (L : ℝ) * HH x.h m ≤ _
    have q : P * HH x.h m ≤ 2 := by
      change P * (x.h + 1 / P) ≤ 2
      rw [mul_add, mul_one_div, div_self P0.ne', mul_comm P x.h]
      linarith only [hP]
    calc
      _ ≤ b * P * HH x.h m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le P0.le) b0.le) cut.HH0.le
      _ = b * (P * HH x.h m) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left q b0.le]
  obtain ⟨⟨contrast, _⟩, _, hc, _, _, _⟩ := direction x K₀ m K η
    ((le_max_right _ _).trans ((le_max_left _ _).trans hT)) hlog hwidth hn ηd cut
  have Δ0 : 0 < Δ :=
    pos_of_mul_pos_left (by linarith only [contrast] : 0 < Δ * P) P0.le
  obtain ⟨hm, hN, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have vEq : v r = ((r : ℝ) - 1) / r ^ 2 := by
    have r0 : (r : ℝ) ≠ 0 := by positivity
    unfold v
    field_simp
  have kNear : |k - v r| ≤ θ := by
    rw [vEq]
    simpa only [k, f, Δ] using prefactor x K₀ m K η ((le_max_right _ _).trans hT) hlog hwidth hn ηk cut
  have θr : θ ≤ ρ := min_le_left _ _
  have hk : ρ ≤ k := by
    have E := (abs_le.mp kNear).1
    dsimp only [ρ] at *
    linarith only [E, θr]
  obtain ⟨vi, vo⟩ := cut.central_variances
  have eη : 8 * η ≤ θ := by linarith only [ηθ]
  have vi' := vi.trans eη
  have vo' := vo.trans eη
  have baseLow {z : ℝ} (hz : |z - v r| ≤ θ) : ρ ≤ z := by
    have H := (abs_le.mp hz).1
    dsimp only [ρ] at *
    linarith only [H, θr]
  have cov' (u : Fin x.n → ℝ) (hu : Centred m u) :
      |avg x.n m (fun σ => T₀ σ * lin u (chain m x.d σ K)) - k * ∑ i, c i * u i| ≤
        (e * S) * √(normSq u) := by
    have H := cov cut ηc hP hW hu
    dsimp only at H
    rw [normalized_direction_pairing f hu Δ0] at H
    have same : Locate.knorm x.d (ind x.F) * (Δ * ∑ i, c i * u i) / weight x.n x.d m K =
        k * ∑ i, c i * u i := by dsimp only [k]; ring
    change |avg x.n m (fun σ => T₀ σ * lin u (chain m x.d σ K)) -
      Locate.knorm x.d (ind x.F) * (Δ * ∑ i, c i * u i) / weight x.n x.d m K| ≤ _ at H
    rw [same] at H
    exact H
  have mo := (mom cut ηm L Smin Lmax).1
  have Mo : avg x.n m (fun σ => (T₀ σ) ^ 2) ≤ (√M * S) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt M0.le]
    simpa only [T₀, Nat.reduceAdd, sq_abs] using mo
  have main := cutoff_projection_norm hm hN T₀ hc ρ0 hk
    (show 0 ≤ e * S by positivity) (show 0 ≤ √M * S by positivity) θ0.le
    rfl rfl (baseLow vi') (baseLow vo') vi' vo' kNear Mo cov'
  have budget : (√M * S + e * S) / ρ ≤ C * S := by
    rw [div_le_iff₀ ρ0]
    have eS := mul_le_mul_of_nonneg_right (min_le_left 1 (ε * ρ / 2)) S0
    have eq : C * S * ρ = (√M + 1) * S := by dsimp [C]; field_simp
    rw [eq]
    linarith only [eS]
  have dist : √(normSq (fun i => proj m T₀ (start x.n m x.d K) i - c i)) ≤ ε * S := by
    apply le_of_mul_le_mul_left _ ρ0
    refine main.2.trans ?_
    have eS := mul_le_mul_of_nonneg_right (min_le_right 1 (ε * ρ / 2)) S0
    have θC : 3 * θ * C ≤ ε * ρ / 2 := by
      have H : θ ≤ ε * ρ / (6 * C) := min_le_right _ _
      have H' := (le_div_iff₀ (show 0 < 6 * C by positivity)).mp H
      nlinarith only [H']
    have θCS := mul_le_mul_of_nonneg_right θC S0
    have Q := mul_le_mul_of_nonneg_left budget (show 0 ≤ 3 * θ by positivity)
    linarith only [eS, θCS, Q]
  let p := proj m T₀ (start x.n m x.d K)
  have approx := (pr cut ηp L Lmin Lmax p rfl).2.2.2.1
  have diff : Centred m (fun i => p i - c i) := by
    have hp : Centred m p := proj_centred cut.m0 (by omega)
    simp only [Centred, lin, sum_sub_distrib] at hp hc ⊢
    exact ⟨by rw [hp.1, hc.1, sub_zero], by rw [hp.2, hc.2, sub_zero]⟩
  have scoreDist := chain_score_variance hm hN (d := x.d) diff K
  have sqDist := pow_le_pow_left₀ (Real.sqrt_nonneg _) dist 2
  have sq0 : 0 ≤ normSq (fun i => p i - c i) := sum_nonneg fun _ _ => sq_nonneg _
  change √(normSq (fun i => p i - c i)) ^ 2 ≤ (ε * S) ^ 2 at sqDist
  rw [Real.sq_sqrt sq0, mul_pow] at sqDist
  refine ⟨main.1.trans budget, dist, ?_⟩
  have linSub (X : Finset (Fin x.n)) : lin (fun i => p i - c i) X = lin p X - lin c X := by
    simp only [lin, sum_sub_distrib]
  calc
    _ ≤ avg x.n m (fun σ =>
        2 * (T₀ σ - lin p (chain m x.d σ K)) ^ 2 +
        2 * lin (fun i => p i - c i) (chain m x.d σ K) ^ 2) := by
      apply avg_mono
      intro σ _
      rw [linSub]
      nlinarith only [sq_nonneg (T₀ σ - 2 * lin p (chain m x.d σ K) + lin c (chain m x.d σ K))]
    _ ≤ _ := by
      rw [avg_add, avg_mul, avg_mul]
      linarith only [approx, scoreDist, sqDist]

end Last
