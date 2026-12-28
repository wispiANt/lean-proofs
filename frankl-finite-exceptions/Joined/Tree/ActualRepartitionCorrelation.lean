module

public import Joined.MergerPoolSampling
public import Joined.Tree.RepartitionCorrelationBound
public import Joined.Tree.RepartitionPathEstimate

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Along an actual positional descendant path, the covariance is
bounded by its linear part, its contracted higher degrees, and the
finite exclusion errors from the labels previously used. -/
theorem actual_repartition_correlation {m N k l : ℕ}
    (start : RowPair m N) (fresh used : ℕ → RowPair m N)
    (hused : used 0 = start) (hstart₁ : start.1.card = k) (hstart₂ : start.2.card = l)
    (hstep : ∀ j, (used (j+1)).1 = (used j).1 ∪ (fresh j).1 ∧
      (used (j+1)).2 = (used j).2 ∪ (fresh j).2)
    (d : ℕ) (hk : 0 < k) (hl : 0 < l) (hm : (d+3)*k ≤ m) (hN : (d+3)*l ≤ N)
    (hfresh : ∀ j ∈ range d, (fresh j).1 ∈ ((used j).1)ᶜ.powersetCard k ∧
      (fresh j).2 ∈ ((used j).2)ᶜ.powersetCard l)
    (f g : Row m → Row N → ℝ)
    (hf : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hg : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |g X Y| ≤ 1) :
    let Test (X : RowPair m N) :=
      𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        f (π • start.1) (ρ • start.2)*g (π • X.1) (ρ • X.2)
    let F := productMean (univ : Row m) (univ : Row N) k l f
    let G := productMean (univ : Row m) (univ : Row N) k l g
    |repartitionPathAverage (k := k) (l := l) start fresh d Test-F*G| ≤
      (1/2 : ℝ)^d*Real.sqrt
        (lowPositiveEnergy univ univ k l 1 f*lowPositiveEnergy univ univ k l 1 g)+
      (1/4 : ℝ)^d*Real.sqrt (poolSquareMean univ univ k l (fun X Y => f X Y-F)*
        poolSquareMean univ univ k l (fun X Y => g X Y-G))+
      ∑ j ∈ range d, Real.sqrt (2*(((j*k : ℕ) : ℝ)/(m-k-k : ℕ)*((k : ℝ)/(m-k-j*k : ℕ))+
        (((j*l : ℕ) : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-j*l : ℕ)))) := by
  intro Test F G
  let P := repartitionProductPower (univ : Row m) (univ : Row N) k l d g
  let cov := 𝔼 X ∈ slice m k, 𝔼 Y ∈ slice N l, f X Y*P X Y
  let T := repartitionPathAverage (k := k) (l := l) start fresh d Test
  have hX : start.1 ∈ slice m k := mem_powersetCard.mpr ⟨subset_univ _,hstart₁⟩
  have hY : start.2 ∈ slice N l := mem_powersetCard.mpr ⟨subset_univ _,hstart₂⟩
  have hcov : (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
      f (π • start.1) (ρ • start.2)*P (π • start.1) (ρ • start.2)) = cov := by
    calc
      _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N l, f (π • start.1) Y*P (π • start.1) Y :=
        expect_congr rfl fun π _ => uniform_permuted_row hY (fun Y => f (π • start.1) Y*P (π • start.1) Y)
      _ = _ := uniform_permuted_row hX (fun X => 𝔼 Y ∈ slice N l, f X Y*P X Y)
  have hround := actual_repartition_positional_path start fresh used hused hstart₁ hstart₂
    hstep d hk hl hm hN hfresh f g hf hg
  dsimp only at hround
  change |T-(𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
    f (π • start.1) (ρ • start.2)*P (π • start.1) (ρ • start.2))| ≤ _ at hround
  rw [hcov] at hround
  have hspec := repartition_correlation_low_high (univ : Row m) (univ : Row N) k l d hk hl
    (by simp only [card_univ,Fintype.card_fin]; nlinarith only [hm,Nat.zero_le (d*k)])
    (by simp only [card_univ,Fintype.card_fin]; nlinarith only [hN,Nat.zero_le (d*l)]) f g
  change |cov-F*G| ≤ _ at hspec
  change |T-F*G| ≤ _
  rw [show T-F*G=(cov-F*G)+(T-cov) by ring]
  exact (abs_add_le ..).trans (add_le_add hspec hround)

end WindowTree

namespace WindowTree

/-- For a conditional rejection probability, its centered square
energy is at most its mean. This also covers the private-trial
averages used at either endpoint of a repartition path. -/
theorem rejection_probability_variance_le_mean {α β : Type*}
    (I : Finset α) (J : Finset β) (k l : ℕ) (hk : k ≤ I.card) (hl : l ≤ J.card)
    (f : Finset α → Finset β → ℝ)
    (hf : ∀ X ∈ I.powersetCard k, ∀ Y ∈ J.powersetCard l, f X Y ∈ Set.Icc 0 1) :
    let μ := productMean I J k l f
    poolSquareMean I J k l (fun X Y => f X Y-μ) ≤ μ := by
  intro μ
  have hI := powersetCard_nonempty.mpr hk
  have hJ := powersetCard_nonempty.mpr hl
  have he (X : Finset α) (Y : Finset β) : (f X Y-μ)^2 = (f X Y)^2-(2*μ)*f X Y+μ^2 := by ring
  unfold poolSquareMean
  simp_rw [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hI,expect_const hJ]
  change (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, (f X Y)^2)-(2*μ)*μ+μ^2 ≤ μ
  have hh : (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, (f X Y)^2) ≤ μ := by
    refine expect_le_expect fun X hx => expect_le_expect fun Y hy => ?_
    have h := (hf X hx Y hy)
    nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  nlinarith only [hh,sq_nonneg μ]

end WindowTree
