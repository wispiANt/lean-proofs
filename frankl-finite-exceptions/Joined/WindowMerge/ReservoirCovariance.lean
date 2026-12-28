module

public import Joined.WindowMerge.OrderedDisjointReservoir

@[expose] public section

open scoped BigOperators
open Last.Lev

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

noncomputable section

variable {A B O Λ : Type*}
variable [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]

private theorem centered_slice_ms {ι : Type*} (s : Finset ι) (F : ι → ℝ)
    (hs : s.Nonempty) (hF : ∀ x ∈ s, F x ∈ Set.Icc (0:ℝ) 1) :
    let p := 𝔼 x ∈ s, F x
    (𝔼 x ∈ s, (F x-p)^2) ≤ p*(1-p) := by
  intro p
  have hexpand (x : ι) : (F x-p)^2 = (F x)^2-2*p*F x+p^2 := by ring
  simp_rw [hexpand]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const hs]
  have hsq : (𝔼 x ∈ s, (F x)^2) ≤ p := by
    apply Finset.expect_le_expect
    intro x hx
    nlinarith only [mul_nonneg (hF x hx).1 (sub_nonneg.mpr (hF x hx).2)]
  change _ - 2*p*p+p^2 ≤ _
  nlinarith only [hsq]

private theorem centered_slice_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ) :
    ∑ x ∈ s, (F x-(𝔼 y ∈ s, F y)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.expect_eq_sum_div_card]
  by_cases h : s.card = 0
  · simp [Finset.card_eq_zero.mp h]
  · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp
    ring

set_option maxHeartbeats 700000 in
/-- Covariance of bounded tests that are independent given two enlarged disjoint
reservoirs. The factor is the degree-one multiplier on the reservoir slices. -/
theorem ordered_reservoir_covariance
    [Nonempty ((A ⊕ (B ⊕ O)) ≃ Λ)] (F G : Finset Λ → ℝ)
    (ha : Fintype.card A < Fintype.card Λ) (hb : Fintype.card B < Fintype.card Λ)
    (hF : ∀ U, F U ∈ Set.Icc (0:ℝ) 1) (hG : ∀ V, G V ∈ Set.Icc (0:ℝ) 1) :
    let I : Finset Λ := Finset.univ
    let a := Fintype.card A
    let b := Fintype.card B
    let E := (A ⊕ (B ⊕ O)) ≃ Λ
    let L (e : E) := Finset.univ.image (e ∘ Sum.inl)
    let R (e : E) := Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl)
    let p := 𝔼 e : E, F (L e)
    let q := 𝔼 e : E, G (R e)
    |(𝔼 e : E, F (L e)*G (R e))-p*q| ≤
      Real.sqrt (((a:ℝ)/(I.card-b:ℕ))*((b:ℝ)/(I.card-a:ℕ))) *
        Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
  intro I a b E L R p q
  have hc : Fintype.card Λ = a+b+Fintype.card O := by
    simpa [a, b, add_assoc] using
      (Fintype.card_congr (Classical.choice (inferInstance : Nonempty E))).symm
  have hab : a+b ≤ I.card := by simp only [I, Finset.card_univ]; omega
  let X : Finset (A ⊕ (B ⊕ O)) := (Finset.univ : Finset A).map ⟨Sum.inl, Sum.inl_injective⟩
  let Y : Finset (A ⊕ (B ⊕ O)) := (Finset.univ : Finset B).map
    ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
  have hX : X.card = a := by simp [X, a]
  have hY : Y.card = b := by simp [Y, b]
  have hXL (e : E) : X.image e = L e := by
    simp only [X, L, Finset.map_eq_image, Finset.image_image]
    rfl
  have hYR (e : E) : Y.image e = R e := by
    simp only [Y, R, Finset.map_eq_image, Finset.image_image]
    rfl
  have hp : p = 𝔼 U ∈ I.powersetCard a, F U := by
    rw [show p = 𝔼 e : E, F (L e) by rfl, Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    have h := ordered_image_uniform X F
    simp_rw [hXL, hX] at h
    exact h
  have hq : q = 𝔼 V ∈ I.powersetCard b, G V := by
    rw [show q = 𝔼 e : E, G (R e) by rfl, Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    have h := ordered_image_uniform Y G
    simp_rw [hYR, hY] at h
    exact h
  let F₀ (U : Finset Λ) := F U-p
  let G₀ (V : Finset Λ) := G V-q
  have hcenter : (𝔼 e : E, F₀ (L e)*G₀ (R e)) = (𝔼 e : E, F (L e)*G (R e))-p*q := by
    have hx (e : E) : F₀ (L e)*G₀ (R e) =
        F (L e)*G (R e)-q*F (L e)-p*G (R e)+p*q := by dsimp [F₀,G₀]; ring
    simp_rw [hx, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Fintype.expect_const]
    change _ - q*p-p*q+p*q = _
    ring
  have hf₀ : ms I a F₀ ≤ p*(1-p) := by
    have hsa : (I.powersetCard a).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
    simpa only [ms, F₀, hp] using (centered_slice_ms (I.powersetCard a) F hsa fun U _ => hF U)
  have hg₀ : ms I b G₀ ≤ q*(1-q) := by
    have hsb : (I.powersetCard b).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
    simpa only [ms, G₀, hq] using (centered_slice_ms (I.powersetCard b) G hsb fun V _ => hG V)
  have hGsum : ∑ V ∈ I.powersetCard b, G₀ V = 0 := by
    simpa only [G₀, hq] using (centered_slice_sum (I.powersetCard b) G)
  rw [← hcenter, ordered_disjoint_reservoir_pairing]
  have hspec := centered_disjoint_rows_covariance I a b hab
    (by simpa [I, a] using ha) (by simpa [I, b] using hb) F₀ G₀ hGsum
  refine hspec.trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf₀) (Real.sqrt_nonneg _))
    (Real.sqrt_le_sqrt hg₀) (Real.sqrt_nonneg _) (by positivity)

end
end WindowMerge
