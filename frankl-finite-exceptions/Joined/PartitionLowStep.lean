module

public import Joined.PartitionLowBad

@[expose] public section

open Finset LastStretch
open scoped BigOperators

set_option maxHeartbeats 800000

namespace WindowCompare

theorem partition_low_step {V W : Finset ℕ} {h k l : ℕ} {η : ℝ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hη : 0 < η) (hη' : η ≤ 1/1000)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hinc : PartitionIncreasing V W (fun A B => -F A B))
    (hcap : partitionLinkCap V W k l F η)
    (hb₀ : (1 : ℝ)/h ≤ partitionMean V W k l F)
    (hb₁ : partitionMean V W k l F ≤ 1/10000)
    (hsmall : 3*(2*(1+128/η)/(h : ℝ)^2) ≤ 1/4) :
    let b := partitionMean V W k l F
    ∃ P ⊆ V, P.card = k ∧ ∃ Q ⊆ W, Q.card = l ∧ F P Q = 0 ∧
      partitionMean (sdiff V P) (sdiff W Q) k l F ≤
        b + (9*(2*(1+128/η))+6*32)*Real.sqrt b/(h : ℝ)^2 ∧
      partitionLinkCap (sdiff V P) (sdiff W Q) k l F (2*η) := by
  classical
  let b := partitionMean V W k l F
  let ρ := partitionLinearRemainder V W h k l F
  let L := partitionFirstOrder V W k l F
  let K := 2*(1+128/η)
  let F' (A B : Finset ℕ) := F B A
  have hF₀ (A B : Finset ℕ) : 0 ≤ F A B := (hF A B).elim (fun h => h.symm ▸ le_rfl) (fun h => h.symm ▸ zero_le_one)
  have hF₁ (A B : Finset ℕ) : F A B ≤ 1 := (hF A B).elim (fun h => h.symm ▸ zero_le_one) (fun h => h.symm ▸ le_rfl)
  have hv : 2*k ≤ V.card := by rw [hV]; nlinarith
  have hw : 2*l ≤ W.card := by rw [hW]; nlinarith
  have hR₀ : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨x,hx,y,hy,hxy,hmin,hnext⟩ := partition_first_two (show 2 ≤ V.card by omega)
  obtain ⟨z,hz,w,hw',hzw,hmin',hnext'⟩ := partition_first_two (show 2 ≤ W.card by omega)
  let bad₁ := partitionBadLeft V W k l x y (2*η) F
  let bad₂ := partitionBadLeft W V l k z w (2*η) F'
  let bad (P Q : Finset ℕ) := bad₁ P Q ∨ bad₂ Q P
  have hbad : partitionMean V W k l (fun P Q => if bad P Q then 1 else 0) ≤ K/(h : ℝ)^2 := by
    have h₁ := partition_low_bad_left hV hW hh hk hl hx hy hxy hη F hF₀ hF₁ hcap.1
    have h₂ := partition_low_bad_left hW hV hh hl hk hz hw' hzw hη F'
      (fun A B => hF₀ B A) (fun A B => hF₁ B A) hcap.2
    have he (P Q : Finset ℕ) : (if bad P Q then (1 : ℝ) else 0) ≤
        (if bad₁ P Q then 1 else 0) + (if bad₂ Q P then 1 else 0) := by
      by_cases h₁ : bad₁ P Q <;> by_cases h₂ : bad₂ Q P <;> norm_num [bad,h₁,h₂]
    refine (partitionMean_mono he).trans ?_
    rw [partitionMean_add, show partitionMean V W k l (fun P Q => if bad₂ Q P then (1 : ℝ) else 0) =
      partitionMean W V l k (fun Q P => if bad₂ Q P then (1 : ℝ) else 0) from
        partition_average_commute V W k l _]
    exact (add_le_add h₁ h₂).trans_eq (by dsimp [K]; ring)
  have hρ : partitionMean V W k l (fun A B => |ρ A B|) ≤ 32*Real.sqrt b/(h : ℝ)^2 := by
    have hrho := partition_linear_remainder_bound hV hW (by omega) hk hl F hF₀ hF₁
    let s := partitionMean V W k l (fun A B => ρ A B ^ 2)
    have hs : 0 ≤ s := partitionMean_nonneg fun _ _ => sq_nonneg _
    have hb : 0 ≤ b := partitionMean_nonneg hF₀
    have hhR : 0 < (h : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    have hscale := pow_le_pow_left₀ (show 0 ≤ (h : ℝ)/2 by positivity)
      (show (h : ℝ)/2 ≤ (h : ℝ)-1 by linarith) 4
    have he := (mul_le_mul_of_nonneg_right hscale hs).trans hrho
    have hesq : Real.sqrt s * (h : ℝ)^2 ≤ 32 * Real.sqrt b := by
      have hhx := Real.sq_sqrt hs
      have hhy := Real.sq_sqrt hb
      have hh3 : (Real.sqrt s * (h : ℝ)^2)^2 ≤ (32*Real.sqrt b)^2 := by
        rw [mul_pow, mul_pow, hhx, hhy]
        change ((h : ℝ)/2)^4 * s ≤ 54*b at he
        nlinarith only [he,hb]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh3
    exact (partition_abs_mean_bound (by omega) (by omega) ρ).trans ((le_div_iff₀ hhR).mpr hesq)
  have hbη := partition_link_cap_mean hV (by omega) hk F hcap.1
  obtain ⟨hm,hvF,_⟩ := partition_linear_moments hk hl (show k < V.card by omega) (show l < W.card by omega) F hF₀ hF₁
  have hmom := partition_low_moment_bound hk hl hv hw hη.le hη' F hF₀ hF₁ hb₁ hbη hcap.1 hcap.2
  have hmono := partition_linear_monotone (show k < V.card by omega) (show l < W.card by omega) F hinc
  have hweight := partition_low_link_weight (show k ≤ V.card by omega) (show l ≤ W.card by omega)
    (by norm_num : (0 : ℝ) < 1/8) F L hinc hmono hm hvF hmom (by linarith)
  obtain ⟨P,hP,hPc,Q,hQ,hQc,hF',hgood,hdrop⟩ := partition_low_selection
    (show k ≤ V.card by omega) (show l ≤ W.card by omega) F L ρ bad (by linarith : (2 : ℝ) ≤ h) hK (by norm_num : (0 : ℝ) ≤ 32)
    hF rfl (partitionMean_nonneg hF₀) (by linarith : b ≤ 1/4) hb₀ hbad hsmall hρ hweight
  refine ⟨P,hP,hPc,Q,hQ,hQc,hF',?_,?_⟩
  · change partitionMean (sdiff V P) (sdiff W Q) k l F ≤ _
    convert hdrop using 1
    dsimp only [ρ, partitionLinearRemainder, L, b]
    ring
  · have h₁ : ¬bad₁ P Q := fun h => hgood (Or.inl h)
    have h₂ : ¬bad₂ Q P := fun h => hgood (Or.inr h)
    have ha : k ≤ (sdiff V P).card := by rw [card_sdiff_of_subset hP,hPc]; omega
    have hb : l ≤ (sdiff W Q).card := by rw [card_sdiff_of_subset hQ,hQc]; omega
    refine ⟨?_,?_⟩
    · exact partition_link_cap_after ha F hinc hx hy hmin hnext
        (fun h => h₁ (Or.inl h)) (fun hx => le_of_not_gt fun h => h₁ (Or.inr (Or.inl ⟨hx,h⟩)))
        (fun hy => le_of_not_gt fun h => h₁ (Or.inr (Or.inr ⟨hy,h⟩)))
    · exact partition_link_cap_after hb F' (partition_flip_increasing _ hinc) hz hw' hmin' hnext'
        (fun h => h₂ (Or.inl h)) (fun hx => le_of_not_gt fun h => h₂ (Or.inr (Or.inl ⟨hx,h⟩)))
        (fun hy => le_of_not_gt fun h => h₂ (Or.inr (Or.inr ⟨hy,h⟩)))

end WindowCompare
