module

public import FixedProof.LocationScores
public import FixedProof.AtomPrefactor
public import FixedProof.ThirdScales
public import FixedProof.Scale

@[expose] public section

open Finset LastTools LastClose
open scoped BigOperators

namespace Last

private theorem mean_contrast_identity {n m : ℕ} {a : Fin n → ℝ}
    (hm : 0 < m) (hn : m < n) (zero : ∑ x, a x = 0) :
    let V := √((m : ℝ) * (1 - (m : ℝ) / n))
    (lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) * V =
      -lin a (inside n m) / V := by
  let M : ℝ := m
  let N : ℝ := (n - m : ℕ)
  have M0 : 0 < M := by unfold M; positivity
  have N0 : 0 < N := by unfold N; exact_mod_cast (show 0 < n - m by omega)
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have balance := split_sides (m := m) a
  rw [zero] at balance
  have out : lin a (inside n m)ᶜ = -lin a (inside n m) := by
    change 0 = lin a (inside n m) + lin a (inside n m)ᶜ at balance
    linarith only [balance]
  have eq : (m : ℝ) * (1 - m / n) = M * N / (M + N) := by
    dsimp [M, N]
    rw [Nat.cast_sub hn.le, show (m : ℝ) + ((n : ℝ) - m) = n by ring]
    field_simp
  dsimp only
  rw [out, eq]
  exact Curved.normalizer M0 N0

set_option maxHeartbeats 1400000 in
/-- The location norm, centred prefix correlation and central atom give
the variance prefactor in the covariance argument of Lemma 61. -/
theorem location_projection_prefactor {r : ℕ} (hr : 3 ≤ r) {ξ ε : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hε : 0 < ε) :
    ∃ T γ : ℝ, 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → Cut r x.n x.t x.u x.d m K x.h η x.F →
        let a := Locate.dir x.d (ind x.F)
        let Δ := lin a (inside x.n m)ᶜ / (x.n - m : ℕ) - lin a (inside x.n m) / (m : ℝ)
        |Locate.knorm x.d (ind x.F) * Δ / weight x.n x.d m K -
          (((r : ℝ) - 1) / r ^ 2)| ≤ ε := by
  let e := min (ε / 8) (1 / 2)
  have e0 : 0 < e := by dsimp [e]; positivity
  have e1 : e ≤ 1 / 2 := min_le_right _ _
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have phi0 := phi_pos (0 : ℝ)
  let z := e * phi 0 / (2 * r)
  have z0 : 0 < z := by dsimp [z]; positivity
  obtain ⟨Tlog, _, logW⟩ := Locate.pow64_of_log hξ0
  obtain ⟨Tatom, γa, γa0, atom⟩ := block_atom_at_cut hr hξ0 e0
  obtain ⟨_, Tdir, γd, _, γd0, direction⟩ := location_at_cut hr hξ0 hξ1 e0
  obtain ⟨_, _, _, _, limits⟩ := Locate.location_full hr hξ0 hξ1
  obtain ⟨Tk, _, _, kn⟩ := limits z z0
  obtain ⟨Th, s⟩ := range_three_scales hr hξ0 (lt_min γa0 e0)
  let T := max (max Tlog 2) (max (max Tdir Tk) (max Tatom Th))
  let γ := min γa γd
  refine ⟨T, γ, lt_min γa0 γd0, ?_⟩
  intro x K₀ m K η ht hl hw hn hη cut a Δ
  have Tleft : max Tlog 2 ≤ (x.t : ℝ) := (le_max_left _ _).trans ht
  have Tright : max (max Tdir Tk) (max Tatom Th) ≤ (x.t : ℝ) := (le_max_right _ _).trans ht
  have t2 : (2 : ℝ) ≤ x.t := (le_max_right _ _).trans Tleft
  have w64 := logW x.t x.w ((le_max_left _ _).trans Tleft) x.w_pos hl
  have w8 : 8 * (x.t : ℝ) ≤ x.w := by
    have t1 : (1 : ℝ) ≤ x.t := by linarith only [t2]
    have t8 : (8 : ℝ) ≤ (x.t : ℝ) ^ 3 := (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) t2 3)
    have h4 := (pow_le_pow_right₀ t1 (by norm_num : (4 : ℕ) ≤ 64)).trans w64
    exact (mul_le_mul_of_nonneg_right t8 (Nat.cast_nonneg x.t)).trans_eq (by ring) |>.trans h4
  have s0 := (Locate.sig_bounds hr x.toData w8).1
  have sInv := (Locate.sig_bounds hr x.toData w8).2.2.1
  have s2 := (Locate.sig_bounds hr x.toData w8).2.2.2
  have hcard : (block x.n x.d (x.m K₀) K₀).card ≤ x.F.card :=
    x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl hn)
  have k : |Locate.knorm x.d (ind x.F) - sig x.toData * phi 0| ≤ z :=
    (kn x.toData K₀ x.F ((le_max_right _ _).trans ((le_max_left _ _).trans Tright))
      hl hw x.largest.1 x.largest.2.1 x.shifted hcard).1
  have kr : |Locate.knorm x.d (ind x.F) / (sig x.toData * phi 0) - 1| ≤ e := by
    have mulInv : 1 ≤ (sig x.toData) * (2 * r) :=
      (div_le_iff₀ s0).mp sInv |>.trans_eq (mul_comm _ _)
    have lo : z ≤ e * (sig x.toData * phi 0) := by
      dsimp [z]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left mulInv (show 0 ≤ e * phi 0 by positivity)]
    have denom := mul_pos s0 phi0
    rw [div_sub_one denom.ne', abs_div, abs_of_pos denom]
    exact (div_le_iff₀ denom).mpr (k.trans lo)
  have ha : ∑ y, a y = 0 := by
    unfold a Locate.dir
    rw [← sum_div, Locate.sum_cen _ x.n_pos, zero_div]
  have hmn : m < x.n := by have := cut.N0; omega
  let V := √((m : ℝ) * (1 - (m : ℝ) / x.n))
  have V0 : 0 < V := by
    have lt : (m : ℝ) / x.n < 1 := (div_lt_one (by exact_mod_cast x.n_pos)).mpr (by exact_mod_cast hmn)
    exact Real.sqrt_pos.mpr (mul_pos cut.m0' (sub_pos.mpr lt))
  have hΔ := (direction x K₀ m K η ((le_max_left _ _).trans ((le_max_left _ _).trans Tright))
    hl hw hn (hη.trans (min_le_right _ _)) cut).2.2.2
  have close : |Δ * V - 1| ≤ e := by
    rw [mean_contrast_identity cut.m0 hmn ha]
    simpa only [lin, inside, V] using hΔ
  have hs := (s x.toData ((le_max_right _ _).trans ((le_max_right _ _).trans Tright)) hl cut).2
  have W := atom x m K η ((le_max_left _ _).trans ((le_max_right _ _).trans Tright)) hl
    (hη.trans (min_le_left _ _)) (hs.trans (min_le_left _ _)) cut
  have main := atom_prefactor e0.le e1 V0 s0 phi0 kr close W
  have P1 : 1 ≤ √(m : ℝ) := (Real.le_sqrt (by norm_num) cut.m0'.le).mpr
    (by norm_num; exact_mod_cast Nat.one_le_iff_ne_zero.mpr cut.m0.ne')
  have hsmall : x.h ≤ e :=
    ((le_mul_of_one_le_right x.h_pos.le P1).trans hs).trans (min_le_right _ _)
  have pp : x.p ≤ 1 := by
    have k := x.toData.p_le
    have hηr := cut.hη
    have hη : η ≤ 1 / 100 := by linarith only [cut.η1]
    have q : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
    linarith only [k, cut.hhη, hη, q]
  have pp0 : 0 ≤ x.p := (one_div_nonneg.mpr r0.le).trans x.toData.p_ge
  have sigLe : sig x.toData ^ 2 ≤ 1 := by
    have e : sig x.toData ^ 2 = x.p * (1 - x.p) := by rw [s2]; rfl
    rw [e]
    exact (mul_le_of_le_one_right pp0 (by linarith only [pp0])).trans pp
  have target : |sig x.toData ^ 2 - ((r : ℝ) - 1) / r ^ 2| ≤ x.h := by
    have pr : (1 : ℝ) / r ≤ 1 := div_le_one (by positivity) |>.mpr (by exact_mod_cast (show 1 ≤ r by omega))
    have pr0 : (0 : ℝ) ≤ 1 / r := by positivity
    have pp' : x.p - 1 / (r : ℝ) ≤ x.h := by linarith only [x.toData.p_le]
    have pp'0 : 0 ≤ x.p - 1 / (r : ℝ) := sub_nonneg.mpr x.toData.p_ge
    have e : sig x.toData ^ 2 - ((r : ℝ) - 1) / r ^ 2 =
        (x.p - 1 / (r : ℝ)) * (1 - x.p - 1 / (r : ℝ)) := by
      rw [show sig x.toData ^ 2 = x.p * (1 - x.p) from s2.trans rfl]
      field_simp
      ring
    rw [e, abs_mul, abs_of_nonneg pp'0]
    have hm1 : |1 - x.p - 1 / (r : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [pp, pr], by linarith only [pp0, pr0]⟩
    exact (mul_le_of_le_one_right pp'0 hm1).trans pp'
  calc
    _ ≤ |Locate.knorm x.d (ind x.F) * Δ / weight x.n x.d m K - sig x.toData ^ 2| +
        |sig x.toData ^ 2 - ((r : ℝ) - 1) / r ^ 2| := abs_sub_le _ _ _
    _ ≤ 7 * e * sig x.toData ^ 2 + x.h := add_le_add main target
    _ ≤ 7 * e * 1 + e := add_le_add (mul_le_mul_of_nonneg_left sigLe (by positivity)) hsmall
    _ ≤ ε := by have q : e ≤ ε / 8 := min_le_left _ _; linarith only [q]

end Last
