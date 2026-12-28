module

public import Joined.Tree.CurvatureActualCellBudgets
public import Joined.Tree.CurvatureRankFourier
public import Joined.Tree.CurvatureSharedLabelProduct

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform Pointwise

namespace WindowTree

/-- Fourier factorization of the shared inside label's linear
correction for a fixed outside split. The coefficient is averaged
with its sign in the actual overlapping law. -/
theorem curvature_shared_score_fourier {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkn : k ≤ n)
    (hRoom : 2*l+(k-1) ≤ n) (hHalf : 2*(k-1) ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0)
    (F G X Y : Row n → ℝ) (hF : ∀ U, |F U| ≤ 1) (hG : ∀ U, |G U| ≤ 1)
    (h : ℝ → ℝ) (hd : ContDiff ℝ 2 (fun x => (h x : ℂ)))
    (hs : HasCompactSupport (fun x => (h x : ℂ))) :
    let S := (∑ x,(c x)^2)/(n : ℝ)
    let H : ℝ → ℂ := fun x => h x
    |𝔼 U ∈ slice n k, 𝔼 z ∈ U, 𝔼 V ∈ Uᶜ.powersetCard (l-1),
      c z*F U*G (insert z V)*h (X U+Y (insert z V))| ≤
      4*(4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k))*(∫ t, ‖𝓕 H t‖) := by
  intro S H
  let Ω := Row n × Fin n × Row n
  let μ (p : Ω) :=
    finiteCountingMass (slice n k) p.1*finiteCountingMass p.1 p.2.1*
      finiteCountingMass (p.1ᶜ.powersetCard (l-1)) p.2.2
  let R (p : Ω) := insert p.2.1 p.2.2
  have hLaw (J : Ω → ℝ) :
      (∑ p : Ω, μ p*J p) = 𝔼 U ∈ slice n k, 𝔼 z ∈ U, 𝔼 V ∈ Uᶜ.powersetCard (l-1), J (U,z,V) := by
    dsimp only [Ω,μ]
    simp only [Fintype.sum_prod_type]
    simp_rw [mul_assoc,← mul_sum,finite_counting_mass_sum]
  have hP (f g : ℝ → ℝ) (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1) :
      |∑ p : Ω, (μ p*(c p.2.1*F p.1*G (R p)))*f (X p.1)*g (Y (R p))| ≤
        4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k) := by
    have hfg (U : Row n) : |F U*f (X U)| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (hF U) (abs_nonneg _) (hf _)
    have hgg (U : Row n) : |G U*g (Y U)| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (hG U) (abs_nonneg _) (hg _)
    have hEq : (∑ p : Ω, (μ p*(c p.2.1*F p.1*G (R p)))*f (X p.1)*g (Y (R p))) =
        𝔼 U ∈ slice n k, 𝔼 z ∈ U, 𝔼 V ∈ Uᶜ.powersetCard (l-1),
          (c z*(F U*f (X U)))*((G (insert z V))*g (Y (insert z V))) := by
      rw [← hLaw (fun p => (c p.2.1*(F p.1*f (X p.1)))*((G (R p))*g (Y (R p))))]
      exact sum_congr rfl fun _ _ => by dsimp only [R]; ring
    rw [hEq]
    let A := (univ : Row n)
    have hh := curvature_shared_label_product_bound A (k-1) l
      (by simp [A]; omega) hl (by simpa only [A,card_univ,Fintype.card_fin] using hRoom)
      (by simpa only [A,card_univ,Fintype.card_fin] using hHalf) c
      (fun U => F U*f (X U)) (fun V => G V*g (Y V)) (fun U _ => hfg U) (fun U _ => hgg U)
    have hk' : k-1+1 = k := by omega
    have hsD (U : Row n) : (univ : Row n) \ U = Uᶜ := by ext x; simp
    simp only [hk',A,hsD,card_univ,Fintype.card_fin,mul_expect] at hh
    refine hh.trans ?_
    refine add_le_add (le_refl _) ?_
    apply Real.sqrt_le_sqrt
    have hMean := (curvature_cell_mean_budget hk hkn c hc).2
    have hMean' :
        (𝔼 U ∈ slice n k, ((∑ y ∈ U,c y)/(k : ℝ))^2) ≤ (∑ x,(c x)^2)/((k : ℝ)*n) := by
      refine (expect_congr rfl (fun U hU => ?_)).trans_le hMean
      rw [expect_eq_sum_div_card,(mem_powersetCard.mp hU).2]
    change (𝔼 U ∈ slice n k, ((∑ y ∈ U,c y)/(k : ℝ))^2) ≤ S/k
    exact hMean'.trans_eq (by dsimp only [S]; ring)
  have hh := curvature_fourier_real_products (univ : Finset Ω)
    (fun p => μ p*(c p.2.1*F p.1*G (R p))) (fun p => X p.1) (fun p => Y (R p)) H
    (4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k)) hd hs hP
  simp only [H,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,← mul_assoc] at hh
  have eq : (∑ p : Ω, μ p*c p.2.1*F p.1*G (R p)*h (X p.1+Y (R p))) =
      𝔼 U ∈ slice n k, 𝔼 z ∈ U, 𝔼 V ∈ Uᶜ.powersetCard (l-1),
        c z*F U*G (insert z V)*h (X U+Y (insert z V)) := by
    rw [← hLaw (fun p => c p.2.1*F p.1*G (R p)*h (X p.1+Y (R p)))]
    exact sum_congr rfl fun _ _ => by dsimp only [R]; ring
  rw [eq] at hh
  simpa only [H,mul_comm (4 : ℝ)] using hh

end WindowTree
