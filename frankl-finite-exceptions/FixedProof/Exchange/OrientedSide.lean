module

public import FixedProof.Exchange.MatchingCosine
public import FixedProof.Exchange.FourierMatching
public import FixedProof.Exchange.SmallParameters

@[expose] public section

/-! Apply the lattice bound to one orientation of the two-sided chain. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

set_option maxHeartbeats 1000000 in
theorem oriented_integrality {r m N L M N' l b : ℕ} {K E k f₀ amin bmin : ℤ}
    {h D δ C θ ρ t err : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (nest : Nested ((r - 1) * L) L f)
    (or : Orders M N' ≃* Orders m N)
    (hm2 : 1 < M) (hM : (m : ℝ) / 2 ≤ M) (hD : 1 ≤ D) (hC₀ : 0 < C)
    (hδ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) (hDm : D ≤ δ * √(m : ℝ))
    (hθ : 0 < θ) (hρ : 0 < ρ) (ht : 0 < t) (he : 0 < err)
    (num : 28 * δ + 14 * (t + (1 / (4 * t)) * (errorConstant r * δ)) +
      14 * (ρ + 2) * θ + 2 / ρ^2 * 4 + (32 / θ^2) * ((C^2 + 2*C) * δ) ≤ err)
    (c : Fin M → ℝ) (d : Fin N' → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0) (hq : ∑ x, c x^2 ≤ D^2)
    (top₁ : 0 < k + (l : ℤ)) (top₂ : 2 * (f₀ + (b : ℤ)) < N')
    (top₃ : (k + (l : ℤ) : ℝ) ≤ (9 / 20 : ℝ) * M)
    (top₄ : (M : ℝ) ≤ 4 * r * (k + (l : ℤ) : ℝ))
    (k0 : 0 ≤ k) (f00 : 0 ≤ f₀)
    (a0 : 0 ≤ amin) (b0 : 0 ≤ bmin)
    (aTop : amin ≤ k + l) (bTop : bmin ≤ f₀ + b)
    (gap : ((k + (l : ℤ) : ℝ) - amin) / M ≤ sizeConstant r * δ)
    (coef : |((r : ℝ) - 1) * (k / ((M : ℝ) - (k + (l : ℤ) : ℝ))) - 1| ≤ sizeConstant r * δ)
    (a' b' : ℤ → ℤ) :
    let B := (r - 1) * L
    let J : Finset ℤ := Icc (-(B : ℤ)) L
    let T := cutoff B L K E f
    let F := partner r B L K E f
    let v := fun j => valueAt F (K + j) (E - j)
    (∀ j ∈ J, amin ≤ a' j ∧ a' j ≤ k + l ∧ bmin ≤ b' j ∧ b' j ≤ f₀ + b) →
    (∀ j ∈ J, ∀ w, v j (or w) =
      valueAt (partnerAverage b l k f₀ (fun z => -((r : ℝ) - 1) * (T (or z) : ℝ))) (a' j) (b' j) w) →
    EE (fun w => ((T (or w) : ℝ) - score c d (inside k 0 w) (outside f₀ 0 w))^2) ≤ δ * D^2 →
    avg (fun w => min |(T w : ℝ) - v (T w) w| 1) ≤ δ →
    norm₂ (maxMoment B L K E 1 F) ≤ C * D / m →
    norm₂ (maxMoment B L K E 2 F) ≤ C * D^2 / m →
    ∑ x, distSq (c x) ≤ (432 * (r : ℝ) * err + 192 * δ^2) * D^2 := by
  intro B J T F v box hv hR hmismatch hmom₁ hmom₂
  let A := k + (l : ℤ)
  let P := orderPrefix (1 : Equiv.Perm (Fin M)) A
  let p := 1 / (2 * D^2)
  let u := fun σ S => or (matching M σ S, 1)
  let H := partnerAverage b l k f₀ (fun z => -((r : ℝ) - 1) * (T (or z) : ℝ))
  let i := fun σ S (w : Orders M N') => T (u σ S * or w)
  let Z := fun σ S (w : Orders M N') => subScore c ((P.image w.1).image (matching M σ S)) - subScore c (P.image w.1)
  let Za := fun σ S (w : Orders m N) => Z σ S (or.symm w)
  have top : 2 * A < M := by
    exact_mod_cast (show (2 : ℝ) * A < M by
      have m0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have htopA : (A : ℝ) ≤ 9 / 20 * M := by simpa only [A, Int.cast_add, Int.cast_natCast] using top₃
      linarith)
  have p0 : 0 < p := by dsimp [p]; positivity
  have p1 : p ≤ 1 / 2 := by
    dsimp [p]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    nlinarith
  have r₀ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := geom.r_ge; omega)
  have δ₁ : δ ≤ 1 := by linarith
  have m₀ : (0 : ℝ) < m := by
    have hm : 0 < m := (show 0 < 12 * r^3 * L by have := geom.r_ge; have := geom.L_pos; positivity).trans_le geom.room
    exact_mod_cast hm
  have M₀ : (0 : ℝ) < M := by linarith
  have hd2 : D ^ 2 ≤ δ^2 * m := by
    have d := pow_le_pow_left₀ (show 0 ≤ D by linarith) hDm 2
    rwa [mul_pow, Real.sq_sqrt m₀.le] at d
  have d₂m : D ^ 2 / m ≤ δ^2 := (div_le_iff₀ m₀).2 hd2
  have dm : D / m ≤ δ^2 := by
    exact (div_le_div_of_nonneg_right (by nlinarith : D ≤ D^2) m₀.le).trans d₂m
  have w₀ : EE (fun w => (maxMoment B L K E 1 F w)^2) +
      2 * √(EE (fun w => (maxMoment B L K E 2 F w)^2)) ≤ (C^2 + 2*C) * δ := by
    rw [← norm₂_sq, ← show norm₂ (maxMoment B L K E 2 F) = √(EE fun w => (maxMoment B L K E 2 F w)^2) from rfl]
    have a₁ : norm₂ (maxMoment B L K E 1 F) ≤ C * δ^2 := hmom₁.trans
      (by rw [mul_div_assoc]; gcongr)
    have a₂ : norm₂ (maxMoment B L K E 2 F) ≤ C * δ^2 := hmom₂.trans
      (by rw [mul_div_assoc]; gcongr)
    have a₃ := pow_le_pow_left₀ (norm₂_nonneg _) a₁ 2
    have e₁ : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
    have e₂ : δ^4 ≤ δ := by
      exact (show δ^4 = (δ^2)^2 by ring).le.trans ((pow_le_pow_left₀ (sq_nonneg δ) e₁ 2).trans e₁)
    nlinarith [mul_le_mul_of_nonneg_left e₁ (show 0 ≤ 2 * C by positivity),
      mul_le_mul_of_nonneg_left e₂ (sq_nonneg C)]
  have low (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) (w : Orders M N') : i σ S w ∈ J :=
    mem_Icc.2 (cutoff_bounds B L K E f _)
  let Δ := fun σ S w => v (T (u σ S * w)) (u σ S * w) - v (T (u σ S * w)) w
  have eqΔ (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) (w : Orders M N') :
      Δ σ S (or w) =
      valueAt H (a' (i σ S w)) (b' (i σ S w)) ((matching M σ S, 1) * w) -
      valueAt H (a' (i σ S w)) (b' (i σ S w)) w := by
    change v (i σ S w) (u σ S * or w) - v (i σ S w) (or w) = _
    rw [show u σ S * or w = or ((matching M σ S, 1) * w) from (map_mul or _ _).symm,
      hv (i σ S w) (low σ S w), hv (i σ S w) (low σ S w)]
  have errQ : noiseAvg p (fun σ S => EE (fun w => (Δ σ S w - Za σ S w)^2)) ≤ errorConstant r * δ := by
    have hq' := matching_partner_moment geom.r_ge hm2 hD hδ.le
      (show 0 ≤ sizeConstant r * δ by unfold sizeConstant; positivity)
      top top₂ top₁ top₃ k0 f00 a0 b0 aTop bTop gap coef J a' b' box i low
      c d hc hd hq (fun w => (T (or w) : ℝ)) hR
    have rew (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) :
        EE (fun w => (Δ σ S w - Za σ S w)^2) =
          EE (fun w : Orders M N' => (Δ σ S (or w) - Z σ S w)^2) := by
      exact Fintype.expect_equiv or.symm.toEquiv _ _ (fun w => by simp [Za])
    have eP (w : Orders M N') : P.image w.1 = orderPrefix w.1 A :=
      (orderPrefix_image w.1 A).symm
    simp only [rew, eqΔ, Z, eP]
    refine hq'.trans ?_
    dsimp [errorConstant]
    have e := mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]) (sq_nonneg (sizeConstant r))
    nlinarith
  have errS : noiseAvg p (fun σ S => EE (fun w => Za σ S w^2)) ≤ 4 := by
    have rew (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) :
        EE (fun w => Za σ S w^2) = EE (fun w => Z σ S w^2) := by
      exact Fintype.expect_equiv or.symm.toEquiv _ _ (fun _ => rfl)
    simp_rw [rew]
    refine (matching_score_moment (N := N') hm2 p0.le p1 P c).trans ?_
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8 * p)).trans_eq (by dsimp [p]; field_simp <;> norm_num)
  have upper := avg_cutoff_cosine geom nest p0.le p1 hθ hρ ht u Za hmismatch w₀ errQ errS
  have hc' : EE (fun σ => ∑ S, wt p S *
      EE (fun w : Equiv.Perm (Fin M) => 1 - Real.cos (2 * Real.pi *
        (subScore c ((P.image w).image (matching M σ S)) - subScore c (P.image w))))) ≤ err := by
    have e (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) :
        EE (fun w => 1 - Real.cos (2 * Real.pi * Za σ S w)) =
          EE (fun w : Equiv.Perm (Fin M) => 1 - Real.cos (2 * Real.pi *
          (subScore c ((P.image w).image (matching M σ S)) - subScore c (P.image w)))) := by
      calc
        _ = EE (fun w => 1 - Real.cos (2 * Real.pi * Z σ S w)) :=
          Fintype.expect_equiv or.symm.toEquiv _ _ fun _ => rfl
        _ = _ := by unfold EE Z; rw [← univ_product_univ, expect_product]; simp
    unfold noiseAvg at upper
    simpa only [e] using upper.trans num
  have aCard : (P.card : ℝ) = A := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin M)) (by omega : 0 ≤ A) (by omega : A ≤ M)
  have h32 : 32 * (∑ x, c x^2) ≤ M := by
    have hh := pow_le_pow_left₀ hδ.le hδ₈ 2
    have hh' := mul_le_mul_of_nonneg_right hh m₀.le
    linarith
  have res := lattice_from_matching hm2 P r₀ hD he.le
    (by rw [aCard]; simpa only [A, Int.cast_add, Int.cast_natCast] using top₄)
    (by rw [aCard, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast (show A * 2 ≤ M by omega))
    c hc hq h32 hc'
  change (∑ x, dz (c x)) ≤ _
  refine res.trans ?_
  have hsmall : D^2 / M ≤ 2 * δ^2 := by
    apply (div_le_iff₀ M₀).2
    exact hd2.trans (by nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg δ)])
  have p' := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 96 * D^2 by positivity)
  ring_nf at p' ⊢
  linarith

end Exchange
