module

public import FixedProof.Compose.LinearComp
public import FixedProof.Compose.GaussianComp
public import FixedProof.Compose.GaussianLift

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
open Last.Comp

/-- One nonnegative Gaussian lift and weight budget for all rates and partner
coefficients in the prescribed ranges. -/
theorem gaussian_difference_system {r : ℕ} {lo hi Qmax bmax : ℝ}
    (hr : 2 ≤ r) (hl : 0 < lo) (hlh : lo ≤ hi) (hQmax : 0 ≤ Qmax) (hbmax : 0 ≤ bmax) :
    ∃ k B : ℝ, 0 < k ∧ 0 ≤ B ∧
      ∀ {a a₁ a₂ b : ℝ}, lo ≤ a → a ≤ a₁ → a ≤ a₂ → a₁ ≤ hi → a₂ ≤ hi →
      0 ≤ b → b ≤ bmax → ∀ (i : Fin r) (Q : ℝ), 0 ≤ Q → Q ≤ Qmax →
      ∃ W : (Fin r → ℝ) → ℝ, Wt 3 W B ∧ (∀ x, 0 ≤ W x) ∧
      ∀ (j : Fin r) (y : ℝ),
        barP j Q W y = Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2) -
          k * (Real.exp (-a₁ * (r / ((r : ℝ) - 1)) * y ^ 2) +
            b * Real.exp (-a₂ * (r / ((r : ℝ) - 1)) * y ^ 2)) := by
  obtain ⟨B, hB, wt⟩ := gw_wt_uniform (ι := Fin r) (u := hi) hl
  let E := Real.exp (hi * Qmax)
  let k := 1 / (2 * (E + bmax * E))
  have hk : 0 < k := by dsimp [k, E]; positivity
  refine ⟨k, E * B + k * (E * B + bmax * (E * B)), hk, by dsimp [E]; positivity, ?_⟩
  intro a a₁ a₂ b hla ha₁ ha₂ hh₁ hh₂ hb hbb i Q q0 qq
  have ha := (hl.trans_le hla).le
  have ha₁' := ha.trans ha₁
  have ha₂' := ha.trans ha₂
  have hh := ha₁.trans hh₁
  have exp_le {d : ℝ} (hd : d ≤ hi) : Real.exp (d * Qmax) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hQmax)
  have bounded {d : ℝ} (hd : lo ≤ d) (dh : d ≤ hi) :
      Wt 3 (normalizedGW i d Q) (E * B) :=
    (normalizedGW_wt i (hl.le.trans hd) q0 qq (wt d hd dh)).mono
      (mul_le_mul_of_nonneg_right (exp_le dh) hB)
  have hw := (bounded hla hh).add
    (((bounded (hla.trans ha₁) hh₁).add ((bounded (hla.trans ha₂) hh₂).smul b)).smul (-k))
  let W := fun x => normalizedGW i a Q x -
    k * (normalizedGW i a₁ Q x + b * normalizedGW i a₂ Q x)
  have hW : Wt 3 W (E * B + k * (E * B + b * (E * B))) := by
    simpa only [W, sub_eq_add_neg, neg_mul, abs_neg, abs_of_nonneg hk.le,
      abs_of_nonneg hb] using hw
  have bound : Wt 3 W (E * B + k * (E * B + bmax * (E * B))) := by
    apply hW.mono
    have hE : 0 ≤ E := (Real.exp_pos _).le
    gcongr
  refine ⟨W, bound, fun x => ?_, fun j y =>
    barP_gaussian_difference j i hr ha ha₁' ha₂' q0 y⟩
  have W0 : 0 ≤ normalizedGW i a Q x := by
    unfold normalizedGW
    have hkap := (Real.exp_pos _).trans_le (exp_le_kap i ha q0)
    exact mul_nonneg (inv_nonneg.mpr hkap.le) (Real.exp_pos _).le
  have dom {d : ℝ} (had : a ≤ d) (dh : d ≤ hi) :=
    (normalizedGW_dominated i ha had q0 qq x).trans
      (mul_le_mul_of_nonneg_right (exp_le dh) W0)
  have hsum : normalizedGW i a₁ Q x + b * normalizedGW i a₂ Q x ≤
      (E + bmax * E) * normalizedGW i a Q x := by
    rw [add_mul, mul_assoc]
    exact add_le_add (dom ha₁ hh₁)
      ((mul_le_mul_of_nonneg_left (dom ha₂ hh₂) hb).trans
        (mul_le_mul_of_nonneg_right hbb (mul_nonneg (Real.exp_pos _).le W0)))
  change 0 ≤ normalizedGW i a Q x - k * _
  rw [sub_nonneg, show k = 1 / (2 * (E + bmax * E)) from rfl, one_div,
    inv_mul_eq_div, div_le_iff₀ (by dsimp [E]; positivity)]
  have hE : 0 ≤ E + bmax * E := by dsimp [E]; positivity
  nlinarith [mul_nonneg hE W0]

/-- Apply the lifted difference to a law of designations. The two rates in the
lift can be the Gaussian majorant and its normal average. -/
theorem gaussian_difference_comp {r : ℕ} {A lo hi Qmax bmax : ℝ}
    (hr : 2 ≤ r) (hl : 0 < lo) (hlh : lo ≤ hi) (hQmax : 0 ≤ Qmax) (hbmax : 0 ≤ bmax) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
    ∀ {a a₁ a₂ b : ℝ}, lo ≤ a → a ≤ a₁ → a ≤ a₂ → a₁ ≤ hi → a₂ ≤ hi →
    0 ≤ b → b ≤ bmax → ∀ {n m d K L t u : ℕ}
    {S h ε : ℝ} {c : Fin n → ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (hQ : normSq c / m ≤ Qmax)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R)
    (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε),
      rowScoreMean (r := r) (t := t) (u := u) c f rep g (fun y =>
        scalarGaussian r a y - k * (scalarGaussian r a₁ y + b * scalarGaussian r a₂ y)) ≤
        C * ((r * cst r (6 * A) + r * (6 * A)) *
          (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) := by
  classical
  obtain ⟨k, B, hk, hB, existsW⟩ := gaussian_difference_system hr hl hlh hQmax hbmax
  refine ⟨k, 1 + B, hk, by linarith, ?_⟩
  intro a a₁ a₂ b hla ha₁ ha₂ hh₁ hh₂ hb hbb n m d K L t u S h ε c U f hQ
    rep hrep hrep2 g g0 g1 hmom hε
  let i : Fin r := ⟨0, by omega⟩
  let Q := freeQ m c
  have h₀ (H R) : 0 ≤ Q H R := by unfold Q freeQ; positivity
  have h₁ (H R) : Q H R ≤ Qmax := (freeQ_le_norm c H R).trans hQ
  choose W wB w0 wmean using fun H R => existsW hla ha₁ ha₂ hh₁ hh₂ hb hbb i (Q H R) (h₀ H R) (h₁ H R)
  have res := linear_comp U f hrep hrep2 g0 g1 hmom hε W w0 wB
  unfold rowScoreMean
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep j) σ : ℝ) *
    barP j (Q (σ • holes n m t) (σ • reps n (u + t - 1)))
      (W (σ • holes n m t) (σ • reps n (u + t - 1)))
      (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
        (σ • rowPos n m d (repN t u rep j) K)))) ≤ _ at res
  simpa only [wmean, scalarGaussian] using res

end Last
