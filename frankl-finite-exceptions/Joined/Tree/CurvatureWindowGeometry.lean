module

public import Joined.PairWindowRates
public import Joined.Tree.CurvaturePartnerOdds
public import Joined.Tree.CurvatureWindowBounds

@[expose] public section

open Finset Filter Window WindowRanks
open scoped Topology

namespace WindowTree

/-- Uniform scalar and geometric parameters for applying the actual
finite curvature bounds throughout the short-cutoff sequence. -/
theorem curvature_window_geometry (D : PairCutoffSequence) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hD : D.Valid c₁) (K₀ : ℕ)
    (hρ : LittleO (fun i => let b := Split.pure (D.s.params i) (D.K i); b.α+b.β)
      (fun i => 1/(Split.pure (D.s.params i) (D.K i)).P)) :
    ∀ᶠ i in atTop,
      let p := D.s.params i
      let b := Split.pure p (D.K i)
      let κ := ((min b.K b.g : ℕ) : ℝ)
      let a := ((p.r : ℝ)-1)⁻¹
      let ρ := b.α+b.β
      b.m ≤ p.n ∧ 6*(D.M i+1) ≤ b.K ∧ 6*(D.M i+1) ≤ b.g ∧
      9*b.K ≤ b.m ∧ 9*b.g ≤ b.N ∧ K₀ ≤ min b.K b.g ∧ b.K+b.g = p.d ∧
      -(D.M i : ℤ) ≤ D.L i ∧ D.L i ≤ (D.M i : ℤ) ∧
      1 ≤ b.P ∧ b.P^2 = (D.K i : ℝ) ∧ 320*(D.M i : ℝ) ≤ b.P ∧
      min 1 c₁*b.P^2 ≤ κ ∧ a ∈ Set.Icc 0 (1/2) ∧ 0 ≤ ρ ∧ ρ ≤ 2/b.P ∧
      0 < b.cStar ∧ b.cStar ≤ 2*(1+1/c₁) ∧
      0 < (p.r : ℝ) ∧ b.a ≤ 2/p.r ∧ b.e ≤ 2/p.r ∧
      |(b.K : ℝ)/((b.m : ℝ)-b.K)-a| ≤ ρ ∧ |(b.g : ℝ)/((b.N : ℝ)-b.g)-a| ≤ ρ := by
  let q := max 6 K₀
  have hClip := hD.2.2.2.1 (1/320) (by norm_num)
  have hr₀ := tendsto_atTop.mp hD.1.2.1 3
  filter_upwards [pair_window_room D c₁ hc₁ hD q,pair_window_part_rates D c₁ hc₁ hD,hD.2.1,
    hD.2.2.1.2.1,hClip,hr₀,hD.2.2.2.2,hρ 1 one_pos] with i hRoom hRates hWidth hg hClip hr hf hρ'
  let p := D.s.params i
  let b := Split.pure p (D.K i)
  let κ := ((min b.K b.g : ℕ) : ℝ)
  let a := ((p.r : ℝ)-1)⁻¹
  let ρ := b.α+b.β
  obtain ⟨hm,hK,hG,hI,hO,hKM,hGM⟩ := hRoom
  change 0 < b.K at hK
  change 0 < b.g at hG
  change 9*b.K ≤ b.m at hI
  change 9*b.g ≤ b.N at hO
  change q*(D.M i+1) ≤ b.K at hKM
  change q*(D.M i+1) ≤ b.g at hGM
  have hKdef : b.K = D.K i := rfl
  change c₁*(b.K : ℝ) ≤ b.g at hg
  have hK' : (0 : ℝ) < b.K := by exact_mod_cast hK
  have hP : 0 < b.P := Real.sqrt_pos.mpr hK'
  have hP₁ : 1 ≤ b.P := Real.le_sqrt_of_sq_le
    (show (1 : ℝ)^2 ≤ b.K by rw [one_pow]; exact_mod_cast hK)
  have hP₂ : b.P^2 = (D.K i : ℝ) := (Real.sq_sqrt hK'.le).trans (by rw [hKdef])
  have hKM' : 6*(D.M i+1) ≤ b.K := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hKM
  have hGM' : 6*(D.M i+1) ≤ b.g := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hGM
  have hTh : K₀ ≤ min b.K b.g :=
    le_min ((le_max_right 6 K₀).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hKM))
      ((le_max_right 6 K₀).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hGM))
  have hSize : b.K+b.g = p.d := Nat.add_sub_of_le hWidth.1
  have hCount : 0 < (D.tests i).count := by
    by_contra! hn
    have hEmpty : (univ : Finset (Fin (D.tests i).count)) = ∅ := by
      rw [← card_eq_zero,card_univ,Fintype.card_fin]
      omega
    have hh := hf.2.1
    rw [hEmpty,sum_empty] at hh
    norm_num at hh
  have hT := hf.2.2 ⟨0,hCount⟩
  have hClip' : 320*(D.M i : ℝ) ≤ b.P := by
    change |(D.M i : ℝ)| ≤ (1/320)* |b.P| at hClip
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hP] at hClip
    linarith only [hClip]
  have hcK : min 1 c₁*b.P^2 ≤ κ := by
    dsimp only [κ]
    rw [hP₂,← hKdef,Nat.cast_min]
    exact le_min (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left 1 c₁) hK'.le)
      ((mul_le_mul_of_nonneg_right (min_le_right 1 c₁) hK'.le).trans hg)
  have hr' : (3 : ℝ) ≤ p.r := by exact_mod_cast hr
  have hr₁ : 1 < (p.r : ℝ) := by linarith only [hr']
  have hr₂ : 0 < (p.r : ℝ) := by linarith only [hr']
  have hRa := hRates.1
  have hRe := hRates.2
  have hα : 0 ≤ b.α := sub_nonneg.mpr hRa.2
  have hβ : 0 ≤ b.β := sub_nonneg.mpr hRe.1
  have hρ₀ : 0 ≤ ρ := add_nonneg hα hβ
  have hρ₂ : ρ ≤ 2/b.P := by
    change |ρ| ≤ 1* |1/b.P| at hρ'
    rw [abs_of_nonneg hρ₀,abs_of_nonneg (by positivity : 0 ≤ 1/b.P),one_mul] at hρ'
    exact hρ'.trans (div_le_div_of_nonneg_right (by norm_num) hP.le)
  have ha : a ∈ Set.Icc 0 (1/2) := by
    dsimp only [a]
    refine ⟨inv_nonneg.mpr (by linarith only [hr']),?_⟩
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hr'])
  have hal : b.a ≤ 2/p.r := by
    apply (le_div_iff₀ hr₂).mpr
    rw [mul_comm]
    exact hRa.2.trans (by norm_num)
  have hel : b.e ≤ 2/p.r := by
    apply (le_div_iff₀ hr₂).mpr
    rw [mul_comm]
    exact hRe.2
  have hDen : (1/2 : ℝ) ≤ 1-1/(p.r : ℝ) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hr'] : (2 : ℝ) ≤ p.r)
    linarith only [h]
  have hg₀ : 0 < (b.g : ℝ) := by exact_mod_cast hG
  have hG' : (b.K : ℝ)/b.g ≤ 1/c₁ := by
    apply (div_le_div_iff₀ hg₀ hc₁).mpr
    simpa only [one_mul,mul_comm] using hg
  have hStar : 0 < b.cStar ∧ b.cStar ≤ 2*(1+1/c₁) := by
    unfold Split.cStar
    have hi : 0 < 1-1/(p.r : ℝ) := by linarith only [hDen]
    refine ⟨div_pos (by positivity) hi,?_⟩
    calc
      _ ≤ (1+1/c₁)/(1/2) :=
        (div_le_div_of_nonneg_right (add_le_add_right hG' _) hi.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen)
      _ = _ := by ring
  have hO₁ : |(b.K : ℝ)/((b.m : ℝ)-b.K)-a| ≤ ρ := by
    have h := curvature_partner_odds p.r b.m b.K hr₁
      (by exact_mod_cast (show 0 < b.m by omega)) (Nat.cast_nonneg _)
      (by exact_mod_cast (show 2*b.K ≤ b.m by omega))
    rw [show (p.r : ℝ)*b.K/b.m = (p.r : ℝ)*b.a from mul_div_assoc _ _ _] at h
    change _ ≤ 2* |(p.r : ℝ)*b.a-1| /((p.r : ℝ)-1) at h
    have he : (p.r : ℝ)*b.a-1 = -b.α := by unfold Split.α; ring
    rw [he,abs_neg,abs_of_nonneg hα] at h
    refine h.trans ((div_le_iff₀ (sub_pos.mpr hr₁)).mpr ?_)
    have ht := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (p.r : ℝ)-1 by linarith only [hr']) hα
    have hs := mul_le_mul_of_nonneg_right (show b.α ≤ ρ from le_add_of_nonneg_right hβ) (sub_nonneg.mpr hr₁.le)
    nlinarith only [ht,hs]
  have hO₂ : |(b.g : ℝ)/((b.N : ℝ)-b.g)-a| ≤ ρ := by
    have h := curvature_partner_odds p.r b.N b.g hr₁
      (by exact_mod_cast (show 0 < b.N by omega)) (Nat.cast_nonneg _)
      (by exact_mod_cast (show 2*b.g ≤ b.N by omega))
    rw [show (p.r : ℝ)*b.g/b.N = (p.r : ℝ)*b.e from mul_div_assoc _ _ _]
      at h
    change _ ≤ 2* |b.β| /((p.r : ℝ)-1) at h
    rw [abs_of_nonneg hβ] at h
    refine h.trans ((div_le_iff₀ (sub_pos.mpr hr₁)).mpr ?_)
    have ht := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (p.r : ℝ)-1 by linarith only [hr']) hβ
    have hs := mul_le_mul_of_nonneg_right (show b.β ≤ ρ from le_add_of_nonneg_left hα) (sub_nonneg.mpr hr₁.le)
    nlinarith only [ht,hs]
  exact ⟨hm,hKM',hGM',hI,hO,hTh,hSize,hT.2.2.2.2.2.2.1,hT.2.2.2.2.2.2.2.1,
    hP₁,hP₂,hClip',hcK,ha,hρ₀,hρ₂,hStar.1,hStar.2,hr₂,hal,hel,hO₁,hO₂⟩

end WindowTree
