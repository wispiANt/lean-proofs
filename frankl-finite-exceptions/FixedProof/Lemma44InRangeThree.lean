module

public import FixedProof.Lemma62Mass
public import FixedProof.RangeThreeCutoffMoments
public import FixedProof.ThirdTransition
public import FixedProof.Scores.SizeE

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1400000 in
/-- Apply Lemma 44 to the actual score-clipped test in range III,
using the mass estimate of 62(c) and the first four moments of 62(b). -/
theorem range_three_cutoff_lower {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 →
    ∃ T γ : ℝ, 0 < γ ∧
    ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
      (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let P := √(m : ℝ)
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * P) c x.F cut.shifted cross
      let S : ℝ := transition r m x.d K x.F δ₀
      (-(x.h / v r) * avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) - ε * (1 + x.h * S ^ 2) ≤
        avg x.n m (fun σ => P * Sc.psi (lam r x.n m) (f.cut σ / P))) := by
  choose M δM M0 δM0 mom using (fun i : Fin 4 => range_three_cutoff_moments hr hξ0 hξ1 i.val)
  let δ₁ := univ.inf' (show (univ : Finset (Fin 4)).Nonempty from univ_nonempty) δM
  have hδ₁ : ∀ i : Fin 4, δ₁ ≤ δM i := fun i => inf'_le _ (mem_univ i)
  have δ10 : 0 < δ₁ := (lt_inf'_iff _).mpr (fun i _ => δM0 i)
  refine ⟨δ₁, δ10, ?_⟩
  intro δ₀ δ00 hδ ε ε0 δ hδ0 hband
  choose Tm γm γm0 moments using (fun i : Fin 4 => mom i δ₀ δ00 (hδ.trans (hδ₁ i)))
  let M₀ := ∑ i, M i
  have M₀0 : 0 ≤ M₀ := sum_nonneg fun i _ => (M0 i).le
  obtain ⟨κ, κ0, κ1, lower⟩ := Sc.lemma44_o hr M₀0 (show 0 < ε / 2 by positivity)
  obtain ⟨γs, γs0, width⟩ := Cut.trans_spec hr δ00 κ0 κ1
  obtain ⟨C, Tc, γc, C0, γc0, mass⟩ := range_three_lemma62c hr hξ0 hξ1 δ hδ0 hband
  obtain ⟨Th, scales⟩ := range_three_scales hr hξ0 κ0
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  let γM := univ.inf' (show (univ : Finset (Fin 4)).Nonempty from univ_nonempty) γm
  let TM := univ.sup' (show (univ : Finset (Fin 4)).Nonempty from univ_nonempty) Tm
  have hγM : ∀ i : Fin 4, γM ≤ γm i := fun i => inf'_le _ (mem_univ i)
  have hTM : ∀ i : Fin 4, Tm i ≤ TM := fun i => le_sup' _ (mem_univ i)
  have γM0 : 0 < γM := (lt_inf'_iff _).mpr (fun i _ => γm0 i)
  let γ := min (min (min κ γs) (min γc γf)) (min γM (ε / (2 * C)))
  let T := max (max Tc Th) TM
  refine ⟨T, γ, lt_min (lt_min (lt_min κ0 γs0) (lt_min γc0 γf0))
    (lt_min γM0 (by positivity)), ?_⟩
  intro x K₀ m K η hx hlog hw hn hη cut L P c cross f S
  have Tl := (le_max_left _ _).trans hx
  have ηL := hη.trans (min_le_left _ _)
  have ηR := hη.trans (min_le_right _ _)
  have ηX := ηL.trans (min_le_left _ _)
  have ηY := ηL.trans (min_le_right _ _)
  have P0 : 0 < P := cut.P0
  obtain ⟨s1, _, sfit, _⟩ := width cut (ηX.trans (min_le_right _ _))
  have S1 : 1 ≤ S := Nat.one_le_cast.mpr s1
  have SP : S ≤ κ * P := by
    have z := (mul_le_mul_of_nonneg_left cut.P_le_HH (show 0 ≤ S by positivity)).trans sfit
    change S * (1 / P) ≤ κ at z
    rwa [mul_one_div, div_le_iff₀ P0] at z
  have hP := (scales x.toData ((le_max_right _ _).trans Tl) hlog cut).2
  have ⟨_, frame, fit, cubic⟩ := geom cut (ηY.trans (min_le_right _ _))
  let B := (r - 1) * L
  have LB : L ≤ B := by
    have z := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
    simpa [B] using z
  have tail (k : ℕ) (hk : k ∈ Icc 1 4) :
      avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ k) ≤ M₀ * S ^ k := by
    have ⟨k1, k4⟩ := mem_Icc.mp hk
    let i : Fin 4 := ⟨k - 1, by omega⟩
    have kEq : i.val + 1 = k := by dsimp [i]; omega
    have δ2 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [hband]
    have z := (moments i x K₀ m K η ((hTM i).trans ((le_max_right _ _).trans hx))
      hlog hw hn ((ηR.trans (min_le_left _ _)).trans (hγM i)) cut δ hδ0.le δ2 cross).1
    rw [kEq] at z
    exact z.trans (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => (M0 j).le) (mem_univ i)) (by positivity))
  have cutMass := mass x K₀ m K η ((le_max_left _ _).trans Tl) hlog hw hn (ηY.trans (min_le_left _ _)) cut cross
  have cutMass' :
      -((C / P) * weight x.n x.d m K) ≤
      ∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), weight x.n x.d m (rank K j) *
        (avg x.n m (fun σ => if j ≤ f.cut σ then 1 else 0) - if j ≤ 0 then 1 else 0) := by
    exact (show _ = -(C * (weight x.n x.d m K / P)) by ring).le.trans cutMass
  have bound := lower cut (ηX.trans (min_le_left _ _)) hP S S1 SP B L LB cubic
    (fit.trans (div_le_div_of_nonneg_left cut.m0'.le (by positivity) (by linarith only [cut.r3])))
    f.cut (fun σ _ => ⟨Last.cut_ge _ _ _, Last.cut_le _ (by omega)⟩) tail (C / P) cutMass'
  have epsMass : C / P ≤ ε / 2 := by
    have z := cut.P_inv_le.trans (ηR.trans (min_le_right _ _))
    have q := mul_le_mul_of_nonneg_left z C0.le
    rw [mul_one_div] at q
    exact q.trans_eq (by field_simp [C0.ne'])
  have e : ε / 2 ≤ (ε / 2) * (1 + x.h * S ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by have := mul_nonneg x.h_pos.le (sq_nonneg S); linarith)
  exact (show _ ≤ -(x.h / v r) * avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) -
    C / P - (ε / 2) * (1 + x.h * S ^ 2) by linarith only [epsMass, e]).trans bound

end Last
