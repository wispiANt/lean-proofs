module

public import FixedProof.Lemma62TerminalRows
public import FixedProof.Lemma62PartnerBudget
public import FixedProof.TerminalPartnerTail
public import FixedProof.DesignationAtCut
public import FixedProof.CompositionCutGeometry
public import FixedProof.LongRoomAtCut
public import FixedProof.LocationCutoffProjection

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1800000 in
/-- Lemma 62(a) for the actual clipped test. The uniform designation
and conditional partner exceptions are exponentially small in P. -/
theorem range_three_lemma62a {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) : RangeThree62A r ξ := by
  intro δ δ0 δband q
  obtain ⟨C, δ₁, C0, δ10, proj⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨cmax, Td, γd, cmax0, γd0, loc⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  obtain ⟨γr, γr0, room⟩ := long_clip_room_at_cut hr
  let γb := 1 / (16 * (r : ℝ) ^ 2)
  have γb0 : 0 < γb := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  let δ₀ := δ₁
  obtain ⟨Tn, γn, γn0, norm⟩ := proj δ₀ δ10 le_rfl 1 one_pos
  obtain ⟨γs, γs0, trans⟩ := Cut.trans_spec hr δ10 (κ := 1) one_pos le_rfl
  obtain ⟨Tu, unif⟩ := uniform_designation_exception_in_range_three hr hξ0
    (A := C ^ 2) (C := cmax) (by positivity) δ0
  let D₀ := 4 * (r : ℝ) * (1 + C ^ 2 * Real.exp (2 * cmax))
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have D00 : 0 < D₀ := by dsimp [D₀]; positivity
  obtain ⟨Th, hSmall⟩ := range_three_scales hr hξ0 (ε := δ / (8 * D₀)) (by positivity)
  let M := max 4 (12 * momC (10 * q + 20 : ℕ) * C ^ (10 * q + 20))
  have M4 : 4 ≤ M := le_max_left _ _
  have M0 : 0 < M := by linarith
  let γ := min (min γd γn) (min (min γf γs) (min γr γb))
  refine ⟨δ / 8, M, max (max Td Tn) (max Tu Th), γ, by positivity, M0,
    lt_min (lt_min γd0 γn0) (lt_min (lt_min γf0 γs0) (lt_min γr0 γb0)), ?_⟩
  intro x K₀ m K η hT hlog hw hpure hη cut L B P c cross f I O e X Y T₀
  have tL := (le_max_left _ _).trans hT
  have tR := (le_max_right _ _).trans hT
  have ηL := hη.trans (min_le_left _ _)
  have ηR := hη.trans (min_le_right _ _)
  obtain ⟨_, coord, hc, _, _, _⟩ := loc x K₀ m K η ((le_max_left _ _).trans tL)
    hlog hw hpure (ηL.trans (min_le_left _ _)) cut
  have cNorm := (norm x K₀ m K η ((le_max_right _ _).trans tL) hlog hw hpure
    (ηL.trans (min_le_right _ _)) cut).1
  have ⟨_, frame, fit, _⟩ := geom cut ((ηR.trans (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨_, _, hscale, _⟩ := trans cut ((ηR.trans (min_le_left _ _)).trans (min_le_right _ _))
  let S : ℝ := transition r m x.d K x.F δ₀
  have P0 : 0 < P := cut.P0
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have SP : S ≤ P := by
    have h := (mul_le_mul_of_nonneg_left cut.P_le_HH S0).trans hscale
    change S * (1 / P) ≤ 1 at h
    rwa [mul_one_div, div_le_one P0] at h
  have cP : √(normSq c) ≤ C * P := cNorm.trans (mul_le_mul_of_nonneg_left SP C0.le)
  have qnorm : normSq c ≤ C ^ 2 * m := by
    have h := (Real.sqrt_le_left (show 0 ≤ C * P by positivity)).mp cP
    rwa [mul_pow, Real.sq_sqrt cut.m0'.le] at h
  have fit' : (B : ℝ) ≤ m / (64 * r) := fit
  have Bm : B ≤ m := by
    exact_mod_cast (fit'.trans (div_le_self cut.m0'.le (by linarith only [cut.r3])))
  have Lm : L ≤ m := (by
    have w := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
    simpa [B] using w : L ≤ B).trans Bm
  have repsRoom : x.u + x.t - 1 ≤ x.n - m := by
    have w := frame.he
    have hdm := cut.hdm
    omega
  have win : x.h * P ≤ δ / (8 * D₀) :=
    (hSmall x.toData ((le_max_right _ _).trans tR) hlog cut).2
  have expBudget :
      ((4 * (r : ℝ) * x.h * m) - (δ * P) / 4 +
        (4 * (r : ℝ) * x.h * (C ^ 2 * m)) * Real.exp (2 * cmax)) ≤ -(δ / 8) * P := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * D₀)).mp win
    have hh := mul_le_mul_of_nonneg_right h P0.le
    have e : x.h * P * (8 * D₀) * P = 8 * D₀ * x.h * m := by
      calc
        _ = 8 * D₀ * x.h * (P * P) := by ring
        _ = _ := by rw [show P * P = m from cut.P_sq]
    rw [e] at hh
    dsimp only [D₀] at hh
    nlinarith only [hh]
  refine ⟨?_, ?_, ?_⟩
  · intro rep rep0 rep2
    refine (unif x.toData ((le_max_left _ _).trans tR) hlog cut hc coord cross qnorm repsRoom rep0 rep2).trans ?_
    have D : Real.exp (-(δ * P / 4)) ≤ Real.exp (-(δ / 8) * P) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg δ0.le P0.le]
    exact D.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [M4]))
  · refine (lemma62_terminal_rows cut.m0 Bm Lm f hc C0 cP q).trans ?_
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro w v good a a' groups z hz
    let j := T₀ w v
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
    have extraRoom : 12 * r ^ 3 * L ≤ m :=
      room cut ((ηR.trans (min_le_right _ _)).trans (min_le_left _ _))
    have rs : (r : ℝ) ^ 2 * η ≤ 1 / 16 := by
      have t : η ≤ γb := (ηR.trans (min_le_right _ _)).trans (min_le_right _ _)
      have z := (le_div_iff₀ (show 0 < 16 * (r : ℝ) ^ 2 by positivity)).mp t
      nlinarith only [z]
    have Num := cut.composition_numbers rs frame.hL extraRoom
    have jFit : -((B : ℕ) : ℤ) ≤ j ∧ j ≤ L := co_mem Num.room w v
    have jAbs : |j| ≤ B := abs_le.mpr ⟨jFit.1, jFit.2.trans (by
      have le := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
      exact_mod_cast (show L ≤ B by simpa [B] using le))⟩
    have hX : X w v ⊆ I := Od.im_sub w _
    have hY : Y w v ⊆ O := Od.im_sub v _
    obtain ⟨cx, cy⟩ := row_card Num.toNum w v jAbs
    have accept : f.onOrders j (X w v) (Y w v) := by
      by_cases h : j ≤ -(B : ℤ)
      · exact f.onOrders_nest.bot _ _ _ h
      · exact (co_iff f.onOrders_nest Num.room w v (lt_of_not_ge h) jFit.2).mp le_rfl
    obtain ⟨pI, pO⟩ := lemma62_partner_fractions cut fit' jAbs hX hY cx cy
    have Ebudget : (m : ℝ) ^ (11 / 20 : ℝ) ≤ m := by
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := cut.m0; omega)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le m1 (show (11 / 20 : ℝ) ≤ 1 by norm_num)
    have iB := mul_le_mul pI ((show |lin c (X w v)| ≤ (m : ℝ) ^ (11 / 20 : ℝ) from good.1).trans Ebudget)
      (abs_nonneg _) (show 0 ≤ 4 * (r : ℝ) * x.h from mul_nonneg (by positivity) x.h_pos.le)
    have oB := mul_le_mul pO ((show |lin c (Y w v)| ≤ (m : ℝ) ^ (11 / 20 : ℝ) from good.2).trans Ebudget)
      (abs_nonneg _) (show 0 ≤ 4 * (r : ℝ) * x.h from mul_nonneg (by positivity) x.h_pos.le)
    have normI : (∑ x ∈ I, c x ^ 2) ≤ normSq c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have normO : (∑ x ∈ O, c x ^ 2) ≤ normSq c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have varI := mul_le_mul pI (normI.trans qnorm)
      (sum_nonneg fun _ _ => sq_nonneg _) (show 0 ≤ 4 * (r : ℝ) * x.h from mul_nonneg (by positivity) x.h_pos.le)
    have varO := mul_le_mul pO (normO.trans qnorm)
      (sum_nonneg fun _ _ => sq_nonneg _) (show 0 ≤ 4 * (r : ℝ) * x.h from mul_nonneg (by positivity) x.h_pos.le)
    have bound := score_clip_terminal_partner_tail cut frame (D := δ * P)
      (show 0 ≤ δ * P by positivity) hc cmax0.le coord cross hX hY (mem_Icc.mpr jFit) cx cy
      iB oB varI varO groups z accept
    have shift : -T₀ w v + 1 - z = 1 - j - z := by
      change -j + 1 - z = 1 - j - z
      ring
    rw [shift]
    refine bound.trans ?_
    apply mul_le_mul M4 (Real.exp_le_exp.mpr expBudget) (Real.exp_pos _).le M0.le

end Last
