module

public import FixedProof.CentralSlackFromBounds
public import FixedProof.Proposition60ErrorsAtCut
public import FixedProof.CompositionRangeThree
public import FixedProof.CompositionTailBudget
public import FixedProof.Lemma62Exceptions

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1500000 in
/-- Proposition 60's error terms tend to zero uniformly at the
specific cutoffs and thresholds of the vanishing-scale case. -/
theorem range_three_slack_errors {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) : RangeThreeSlackErrors r ξ := by
  obtain ⟨Cn, δn, Cn0, δn0, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨Ca, Ta, γa, Ca0, γa0, dir⟩ := normalized_location_scores hr hξ0 hξ1
  let orders : Fin 5 → ℕ := ![1, 3, 4, 11, 15]
  choose M δm M0 δm0 moments using (fun i : Fin 5 => range_three_cutoff_moments hr hξ0 hξ1 (orders i))
  let I₅ : Finset (Fin 5) := univ
  have ne : I₅.Nonempty := univ_nonempty
  let δ₁ := min δn (I₅.inf' ne δm)
  have δ10 : 0 < δ₁ := lt_min δn0 ((lt_inf'_iff ne).mpr (fun i _ => δm0 i))
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  let A := 2 * (r : ℝ) + Ca + Cn ^ 2 + M 3 + M 4 + M 1 + 1
  let C₀ := M 0 + M 2
  have A2r : 2 * (r : ℝ) ≤ A := by dsimp [A]; linarith only [Ca0, sq_nonneg Cn, M0 3, M0 4, M0 1]
  have A1 : 1 ≤ A := by linarith only [A2r, r3]
  have A0 : 0 < A := by linarith only [A1]
  have C00 : 0 ≤ C₀ := by dsimp [C₀]; linarith only [M0 0, M0 2]
  have bounds : Ca ≤ A ∧ Cn ^ 2 ≤ A ∧ M 1 ≤ A ∧ M 3 ≤ A ∧ M 4 ≤ A := by
    dsimp [A]
    exact ⟨by linarith only [r0, sq_nonneg Cn, M0 3, M0 4, M0 1],
      by linarith only [r0, Ca0, M0 3, M0 4, M0 1],
      by linarith only [r0, Ca0, sq_nonneg Cn, M0 3, M0 4],
      by linarith only [r0, Ca0, sq_nonneg Cn, M0 1, M0 4],
      by linarith only [r0, Ca0, sq_nonneg Cn, M0 3, M0 1]⟩
  obtain ⟨k, H, Ce, z₀, k0, H0, Ce0, z00, z01, atCut⟩ := proposition60_errors_at_cut hr A1 C00
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  obtain ⟨γr, γr0, room⟩ := long_clip_room_at_cut hr
  obtain ⟨γL, γL0, frac⟩ := long_clip_fraction (1000 * (r : ℝ))
  refine ⟨δ₁, δ10, k, H, k0, H0, ?_⟩
  intro δ₀ δ00 ds δ ε δ0 band ε0
  obtain ⟨Tn, γn, γn0, norms⟩ := norm δ₀ δ00 (ds.trans (min_le_left _ _)) 1 one_pos
  have dm i : δ₀ ≤ δm i := (ds.trans (min_le_right _ _)).trans (inf'_le _ (mem_univ _))
  choose Tm γm γm0 mom using (fun i : Fin 5 => moments i δ₀ δ00 (dm i))
  obtain ⟨a, C, Tq, γq, a0, C0, γq0, exceptional⟩ := range_three_lemma62a hr hξ0 hξ1 δ δ0 band 3
  let z := min z₀ (ε / Ce)
  have z0 : 0 < z := lt_min z00 (by positivity)
  have z1 : z ≤ 1 := (min_le_left _ _).trans z01
  have CeZ : Ce * z ≤ ε := by
    rw [mul_comm Ce z]
    exact (le_div_iff₀ Ce0).mp (min_le_right _ _ : z ≤ ε / Ce)
  let E := C * (Nat.factorial 5 : ℕ) / a ^ 5
  let Er := √C * (Nat.factorial 3 : ℕ) / (a / 2) ^ 3
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have Er0 : 0 ≤ Er := by dsimp [Er]; positivity
  let q := min (z / (2 * A)) (min (z / (1 + E + Er + C))
    (min (1 / 1000) (1 / (192 * A * (r : ℝ) ^ 2))))
  have q0 : 0 < q := lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have qz : q ≤ z / (2 * A) := min_le_left _ _
  have qz' : q ≤ z := qz.trans (div_le_self z0.le (by linarith only [A1]))
  have q1 := qz'.trans z1
  obtain ⟨Ts, γs, γs0, scales⟩ := range_three_uniform_scales hr hξ0 δ00 q0 q1
  let TG := I₅.sup' ne Tm
  let γG := I₅.inf' ne γm
  have γG0 : 0 < γG := (lt_inf'_iff ne).mpr (fun i _ => γm0 i)
  let T := max (max (max Tn TG) (max Ta Tq)) (max Ts 2)
  let γ := min (min (min γn γG) (min γa γq)) (min (min γf γr) (min γL γs))
  refine ⟨T, γ, lt_min (lt_min (lt_min γn0 γG0) (lt_min γa0 γq0))
    (lt_min (lt_min γf0 γr0) (lt_min γL0 γs0)), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut L S c sc cross f B e I O X Y T₀
  let P := √(m : ℝ)
  let D := A * S
  let ep := C * Real.exp (-a * P)
  let er := C / P ^ 3
  have h0 := x.h_pos.le
  have P0 : 0 < P := cut.P0
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have htL := (le_max_left _ _).trans ht
  have htR := (le_max_right _ _).trans ht
  have htN := (le_max_left _ _).trans htL
  have htA := (le_max_right _ _).trans htL
  have hgL := hη.trans (min_le_left _ _)
  have hgR := hη.trans (min_le_right _ _)
  have hgN := hgL.trans (min_le_left _ _)
  have hgA := hgL.trans (min_le_right _ _)
  have hgF := hgR.trans (min_le_left _ _)
  have hgS := hgR.trans (min_le_right _ _)
  obtain ⟨S1, _, sp, hs, hp, ip, ηq⟩ := scales x K₀ m K η ((le_max_left _ _).trans htR)
    hlog hw hn (hgS.trans (min_le_right _ _)) cut
  have S0 : 0 ≤ S := by linarith only [S1]
  have hP : 8 * (r : ℝ) ^ 2 ≤ P := by
    apply le_of_one_div_le_one_div P0
    have qb : q ≤ 1 / (192 * A * (r : ℝ) ^ 2) :=
      (min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine (ip.trans qb).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_nonneg (show 0 ≤ 192 * A - 8 by linarith only [A1]) (sq_nonneg (r : ℝ))]
  have mBig : (1000 : ℝ) ≤ m := by
    rw [← P2]
    have Pb : 32 ≤ P := by nlinarith only [hP, r3, sq_nonneg ((r : ℝ) - 3)]
    nlinarith only [Pb, sq_nonneg (P - 32)]
  have small : 192 * A * (r : ℝ) ^ 2 * η ≤ 1 := by
    have a := ηq.trans ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have b := (le_div_iff₀ (show 0 < 192 * A * (r : ℝ) ^ 2 by positivity)).mp a
    linarith only [b]
  have sη : (r : ℝ) ^ 2 * η ≤ 1 / 16 := by
    have a := mul_le_mul_of_nonneg_right (show 16 ≤ 192 * A by linarith only [A1])
      (show 0 ≤ (r : ℝ) ^ 2 * η by have := cut.η0.le; positivity)
    nlinarith only [a, small]
  have sη' : 2 * (r : ℝ) * η ≤ 1 / 8 := by
    have a := mul_le_mul_of_nonneg_left (show 1 ≤ (r : ℝ) by linarith)
      (show 0 ≤ (r : ℝ) * η by have := cut.η0.le; positivity)
    nlinarith only [sη, a]
  have sh : x.h ≤ 1 / 1000 := cut.hhη.trans (ηq.trans
    ((min_le_right _ _ : q ≤ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have ⟨_, frame, fit, _⟩ := geom cut (hgF.trans (min_le_left _ _))
  have longroom := room cut (hgF.trans (min_le_right _ _))
  have num := cut.composition_numbers sη frame.hL longroom
  have clip := frac cut (hgS.trans (min_le_left _ _))
  have Bcast : (B : ℝ) = ((r : ℝ) - 1) * (L : ℝ) := by
    dsimp [B]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have cl : 1000 * (B : ℝ) ≤ m := by
    rw [Bcast]
    nlinarith only [clip, show (0 : ℝ) ≤ L by positivity]
  obtain ⟨_, coords, cent, _, _, _⟩ := dir x K₀ m K η ((le_max_left _ _).trans htA)
    hlog hw hn (hgA.trans (min_le_left _ _)) cut
  have nrm := (norms x K₀ m K η ((le_max_left _ _).trans htN)
    hlog hw hn (hgN.trans (min_le_left _ _)) cut).1
  have nr : normSq c ≤ A * S ^ 2 := by
    have b := (Real.sqrt_le_left (show 0 ≤ Cn * S by positivity)).mp nrm
    rw [mul_pow] at b
    exact b.trans (mul_le_mul_of_nonneg_right bounds.2.1 (sq_nonneg S))
  have U := cut.composition_long frame A2r S1 ((div_le_one P0).mp (sp.trans q1)) small hP
    cent (fun i => (coords i).trans bounds.1) nr
  have supT i : Tm i ≤ (x.t : ℝ) := (le_sup' _ (mem_univ i)).trans ((le_max_right _ _).trans htN)
  have infG i : η ≤ γm i := (hgN.trans (min_le_right _ _)).trans (inf'_le _ (mem_univ i))
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  have mm i := mom i x K₀ m K η (supT i) hlog hw hn (infG i) cut δ δ0.le band4 cross
  have m2 : avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2 :=
    ((mm 0).1 : _ ≤ M 0 * S ^ 2).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C₀]; linarith only [M0 2]) (by positivity))
  have m5 : avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5 :=
    ((mm 2).1 : _ ≤ M 2 * S ^ 5).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C₀]; linarith only [M0 0]) (by positivity))
  have U4 : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ M 1 * S ^ 4 := by
    have b := (mm 1).1
    change avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ 4) ≤ M 1 * S ^ 4 at b
    simp only [show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]] at b
    exact b
  have APow (j : ℕ) (j1 : 1 ≤ j) : A ≤ A ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ A1 j1
  have Umax : M 1 * S ^ 4 ≤ (A * S) ^ 4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (bounds.2.2.1.trans (APow 4 (by decide))) (by positivity)
  let rep := range 2
  have repS : rep ⊆ range r := range_mono (by omega)
  have rep2 : rep.card = 2 := card_range 2
  have hmom (i : ℕ) (_ : i < r) : dmean x.n m x.t x.u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN x.t x.u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    have hcase : repN x.t x.u rep i ≤ x.u + x.t - 1 := by rw [repN_cases]; split <;> omega
    have b := (mm 4).2.1 _ hcase
    change avg x.n m (fun σ => |(f.rowCut (repN x.t x.u rep i) σ : ℝ)| ^ 16) ≤ M 4 * S ^ 16 at b
    unfold dmean
    simp only [one_mul]
    simp only [show ∀ t : ℝ, |t| ^ 16 = t ^ 16 from fun t => by
      rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, sq_abs, ← pow_mul]] at b
    exact b.trans (mul_le_mul_of_nonneg_right bounds.2.2.2.2 (by positivity))
  have D1 : 1 ≤ D := by dsimp [D]; nlinarith only [S1, A1, mul_nonneg (sub_nonneg.mpr S1) (sub_nonneg.mpr A1)]
  have mD : E2 I O (fun w v => |(T₀ w v : ℝ)| ^ 12) ≤ D ^ 12 := by
    change _ ≤ (A * S) ^ 12
    rw [mul_pow]
    exact ((mm 3).2.2 : _ ≤ M 3 * S ^ 12).trans (mul_le_mul_of_nonneg_right
      (bounds.2.2.2.1.trans (APow 12 (by decide))) (by positivity))
  have Aq : A * q ≤ z / 2 := by
    have v := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp qz
    nlinarith only [v]
  have ip' : 2 / P ≤ z := by
    have v := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp qz
    have w := mul_le_mul_of_nonneg_right A1 q0.le
    rw [show 2 / P = 2 * (1 / P) by ring]
    nlinarith only [v, w, ip]
  have DP : D / P ≤ z := by
    dsimp only [D]
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left sp A0.le).trans (Aq.trans (by linarith only [z0]))
  have hD : x.h * D ≤ z := by
    dsimp only [D]
    rw [show x.h * (A * S) = A * (x.h * S) by ring]
    exact (mul_le_mul_of_nonneg_left hs A0.le).trans (Aq.trans (by linarith only [z0]))
  obtain ⟨exc, hrow, hcross⟩ := exceptional x K₀ m K η ((le_max_right _ _).trans htA)
    hlog hw hn (hgA.trans (min_le_right _ _)) cut cross
  have inv : (1 + E + Er + C) * (1 / P) ≤ z := by
    have q' := (le_div_iff₀ (show 0 < 1 + E + Er + C by positivity)).mp ((min_le_right _ _ : q ≤ _).trans (min_le_left _ _))
    nlinarith only [q', mul_le_mul_of_nonneg_left ip (show 0 ≤ 1 + E + Er + C by positivity)]
  have eb : P ^ 4 * ep ≤ z := by
    refine (composition_exponential_power a0 C0.le P0 4).trans ?_
    change E * (1 / P) ≤ z
    nlinarith only [inv, mul_nonneg (show 0 ≤ 1 + Er + C by positivity) (show 0 ≤ 1 / P by positivity)]
  have ebs : P ^ 2 * √ep ≤ z := by
    have eq : √ep = √C * Real.exp (-(a / 2) * P) := by
      dsimp [ep]
      rw [Real.sqrt_mul C0.le, Real.sqrt_eq_rpow (x := Real.exp _), ← Real.exp_mul]
      congr 2
      ring
    rw [eq]
    refine (composition_exponential_power (show 0 < a / 2 by positivity) (Real.sqrt_nonneg C) P0 2).trans ?_
    change Er * (1 / P) ≤ z
    nlinarith only [inv, mul_nonneg (show 0 ≤ 1 + E + C by positivity) (show 0 ≤ 1 / P by positivity)]
  have ebr : (m : ℝ) * er ≤ z := by
    have eq : (m : ℝ) * er = C * (1 / P) := by dsimp only [er]; rw [← P2]; field_simp
    rw [eq]
    nlinarith only [inv, mul_nonneg (show 0 ≤ 1 + E + Er by positivity) (show 0 ≤ 1 / P by positivity)]
  have ht2 : 2 ≤ x.t := by exact_mod_cast ((le_max_right _ _ : (2 : ℝ) ≤ _).trans htR)
  have epM : ep ≤ z / (m : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos cut.m0')).mpr
    calc
      ep * (m : ℝ) ^ 2 = ep * (P ^ 2) ^ 2 := congrArg (fun w : ℝ => ep * w ^ 2) P2.symm
      _ = P ^ 4 * ep := by ring
      _ ≤ _ := eb
  have epsM : √ep ≤ z / (m : ℝ) := by
    apply (le_div_iff₀ cut.m0').mpr
    calc
      √ep * (m : ℝ) = √ep * P ^ 2 := congrArg (fun w : ℝ => √ep * w) P2.symm
      _ = P ^ 2 * √ep := mul_comm _ _
      _ ≤ _ := ebs
  have erM : er ≤ z / (m : ℝ) := (le_div_iff₀ cut.m0').mpr (by simpa only [mul_comm] using ebr)
  have done := atCut (εpart := ep) (εrow := er) cut U f ht2 repS rep2
    (show 0 ≤ M 1 * S ^ 4 by have := (M0 1).le; positivity)
    U4 Umax hmom (exc rep repS rep2) num fit m2 m5 D1 sc sh sη' mBig cl z0.le (min_le_left _ _)
    (hs.trans qz') (sp.trans qz') ip' hD DP (show 0 ≤ ep by dsimp [ep]; positivity)
    (show 0 ≤ er by dsimp [er]; positivity) epM epsM erM
    (lemma62Good m c) mD hrow hcross
  exact done.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl CeZ) H0.le)

end Last
