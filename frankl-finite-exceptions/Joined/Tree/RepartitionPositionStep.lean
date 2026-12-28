module

public import Joined.Tree.FreshRowProduct
public import Joined.Tree.RepartitionFreshOrderProduct
public import Joined.Tree.RepartitionFreshTransition

@[expose] public section

open Finset Window WindowSlices Last.Lev
open scoped BigOperators Pointwise

namespace WindowTree

private theorem perm_finset_complement {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Row n) :
    π • Aᶜ = (π • A)ᶜ := by
  rw [← image_smul,← image_smul]
  ext x
  rw [mem_image,mem_compl,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩ ⟨z,hz,hzy⟩
    exact mem_compl.mp hy ((π.injective hzy) ▸ hz)
  · intro hx
    exact ⟨π.symm x,mem_compl.mpr (fun hy => hx ⟨π.symm x,hy,π.apply_symm_apply x⟩),π.apply_symm_apply x⟩

private theorem perm_finset_union {n : ℕ} (π : Equiv.Perm (Fin n)) (A B : Row n) :
    π • (A∪B) = (π • A)∪(π • B) := by
  simp only [← image_smul,image_union]

theorem exposed_perm_finset {n : ℕ} (π η : Equiv.Perm (Fin n)) {A B : Row n} (hB : B ⊆ A)
    (hη : ∀ x ∈ A, η x = x) : (π*η) • B = π • B := by
  rw [mul_smul]
  congr 1
  rw [← image_smul]
  change B.image η = B
  rw [image_congr (g := id) (fun x hx => hη x (hB hx)),image_id]

/-- Condition on a fixed positional history, then read a fresh row
in each part and take a uniform half of each union. This identifies
the actual one-stage expectation for every bounded past. -/
theorem fresh_position_repartition_law {m N k l : ℕ}
    (A U B : Row m) (C V D : Row N) (hA : A ⊆ U) (hC : C ⊆ V)
    (hB : B ∈ Uᶜ.powersetCard k) (hD : D ∈ Vᶜ.powersetCard l)
    (g : Equiv.Perm (Fin m) → Equiv.Perm (Fin N) → ℝ)
    (h₁ : ∀ π η ρ, (∀ x ∈ U, η x = x) → g (π*η) ρ = g π ρ)
    (h₂ : ∀ π ρ η, (∀ x ∈ V, η x = x) → g π (ρ*η) = g π ρ)
    (f : Row m → Row N → ℝ) :
    let H (X P : Row m) (Y Q : Row N) :=
      𝔼 X' ∈ (X ∪ P).powersetCard k, 𝔼 Y' ∈ (Y ∪ Q).powersetCard l, f X' Y'
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
      g π ρ*H (π • A) (π • B) (ρ • C) (ρ • D)) =
    𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), g π ρ*
      (𝔼 P ∈ ((π • U)ᶜ).powersetCard k, 𝔼 Q ∈ ((ρ • V)ᶜ).powersetCard l,
        H (π • A) P (ρ • C) Q) := by
  intro H
  have h := private_fresh_order_product U B V D hB hD
    (fun π ρ P Q => g π ρ*H (π • A) P (ρ • C) Q)
    (fun π η hη ρ P Q => by rw [h₁ π η ρ hη,exposed_perm_finset π η hA hη])
    (fun ρ η hη π P Q => by rw [h₂ π ρ η hη,exposed_perm_finset ρ η hC hη])
  simp only [perm_finset_complement,← mul_expect] at h
  refine h.trans (expect_congr rfl fun π _ => ?_)
  rw [expect_comm]
  exact expect_congr rfl fun ρ _ => by simp only [← mul_expect]

set_option maxHeartbeats 650000 in
/-- The exact conditional fresh-position law differs from the usual
independent inclusion transition by the complement-exclusion budget.
The history can retain information about all previously exposed labels. -/
theorem fresh_position_repartition_error {m N k l a b : ℕ}
    (X U P : Row m) (Y V Q : Row N)
    (hX : X.card = k) (hY : Y.card = l)
    (hU : U ∈ Xᶜ.powersetCard a) (hV : V ∈ Yᶜ.powersetCard b)
    (hP : P ∈ (X∪U)ᶜ.powersetCard k) (hQ : Q ∈ (Y∪V)ᶜ.powersetCard l)
    (ha : a < m-k) (hk : k < m-k) (hi : a+k ≤ m-k)
    (hb : b < N-l) (hl : l < N-l) (ho : b+l ≤ N-l)
    (g : Equiv.Perm (Fin m) → Equiv.Perm (Fin N) → ℝ)
    (hg : ∀ π ρ, |g π ρ| ≤ 1)
    (h₁ : ∀ π η ρ, (∀ x ∈ X ∪ U, η x = x) → g (π*η) ρ = g π ρ)
    (h₂ : ∀ π ρ η, (∀ y ∈ Y ∪ V, η y = y) → g π (ρ*η) = g π ρ)
    (f : Row m → Row N → ℝ)
    (hf : ∀ S ∈ slice m k, ∀ T ∈ slice N l, |f S T| ≤ 1) :
    let H (X P : Row m) (Y Q : Row N) :=
      𝔼 S ∈ (X ∪ P).powersetCard k, 𝔼 T ∈ (Y ∪ Q).powersetCard l, f S T
    let Ref := repartitionProductPower (univ : Row m) (univ : Row N) k l 1 f
    |(𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), g π ρ*H (π • X) (π • P) (ρ • Y) (ρ • Q)) -
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), g π ρ*Ref (π • X) (ρ • Y))| ≤
    Real.sqrt (2*(((a : ℝ)/(m-k-k : ℕ))*((k : ℝ)/(m-k-a : ℕ)) +
      ((b : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-b : ℕ)))) := by
  intro H Ref
  let Next (X U : Row m) (Y V : Row N) :=
    (𝔼 P ∈ (Xᶜ \ U).powersetCard k, 𝔼 Q ∈ (Yᶜ \ V).powersetCard l, H X P Y Q)
  let ε := 2*(((a : ℝ)/(m-k-k : ℕ))*((k : ℝ)/(m-k-a : ℕ)) +
      ((b : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-b : ℕ)))
  have hcompl {n : ℕ} (X U : Row n) : (X∪U)ᶜ = Xᶜ \ U := by
    ext x
    simp only [mem_compl,mem_union,mem_sdiff,not_or]
  have hG (X : Row m) (hX : X ∈ slice m k) (Y : Row N) (hY : Y ∈ slice N l)
      (P : Row m) (_ : P ∈ Xᶜ.powersetCard k) (Q : Row N) (_ : Q ∈ Yᶜ.powersetCard l) :
      |H X P Y Q| ≤ 1 := by
    have hN₁ : ((X∪P).powersetCard k).Nonempty := ⟨X,mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp hX).2⟩⟩
    have hN₂ : ((Y∪Q).powersetCard l).Nonempty := ⟨Y,mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp hY).2⟩⟩
    change |𝔼 S ∈ (X∪P).powersetCard k, 𝔼 T ∈ (Y∪Q).powersetCard l, f S T| ≤ 1
    apply abs_le.mpr
    constructor
    · rw [← expect_const hN₁ (-1 : ℝ)]
      refine expect_le_expect fun S hS => ?_
      rw [← expect_const hN₂ (-1 : ℝ)]
      exact expect_le_expect fun T hT => (abs_le.mp (hf S (powersetCard_mono (subset_univ _) hS)
        T (powersetCard_mono (subset_univ _) hT))).1
    · rw [← expect_const hN₁ (1 : ℝ)]
      refine expect_le_expect fun S hS => ?_
      rw [← expect_const hN₂ (1 : ℝ)]
      exact expect_le_expect fun T hT => (abs_le.mp (hf S (powersetCard_mono (subset_univ _) hS)
        T (powersetCard_mono (subset_univ _) hT))).2
  have herr (X : Row m) (hX : X ∈ slice m k) (Y : Row N) (hY : Y ∈ slice N l) :
      (𝔼 U ∈ Xᶜ.powersetCard a, 𝔼 V ∈ Yᶜ.powersetCard b, (Next X U Y V-Ref X Y)^2) ≤ ε := by
    have hx : Xᶜ.card = m-k := by rw [card_compl,(mem_powersetCard.mp hX).2,Fintype.card_fin]
    have hy : Yᶜ.card = N-l := by rw [card_compl,(mem_powersetCard.mp hY).2,Fintype.card_fin]
    have h := fresh_avoidance_product_square Xᶜ Yᶜ a k b l
      (hx.symm ▸ ha) (hx.symm ▸ hk) (hx.symm ▸ hi)
      (hy.symm ▸ hb) (hy.symm ▸ hl) (hy.symm ▸ ho) (fun P Q => H X P Y Q) (hG X hX Y hY)
    have href : (𝔼 V ∈ Yᶜ.powersetCard l, 𝔼 U ∈ Xᶜ.powersetCard k, H X U Y V) = Ref X Y := by
      rw [expect_comm]
      exact fresh_product_repartition_transition _ X _ Y k l hX hY f
    rw [← expect_comm]
    simpa only [Last.disMean_eq,dis_apply,href,Next,hx,hy,ε] using h
  have hactual := fresh_position_repartition_law X (X∪U) P Y (Y∪V) Q
    subset_union_left subset_union_left hP hQ g h₁ h₂ f
  dsimp only at hactual
  rw [hactual]
  simp only [perm_finset_union,hcompl]
  rw [← expect_sub_distrib]
  simp only [← expect_sub_distrib,← mul_sub]
  let W := (univ : Finset (Equiv.Perm (Fin m))) ×ˢ (univ : Finset (Equiv.Perm (Fin N)))
  let R (z : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
    Next (z.1 • X) (z.1 • U) (z.2 • Y) (z.2 • V)-Ref (z.1 • X) (z.2 • Y)
  change |𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), g π ρ*R (π,ρ)| ≤ Real.sqrt ε
  rw [← expect_product (f := fun z => g z.1 z.2*R z)]
  have hW : W.Nonempty := univ_nonempty.product univ_nonempty
  have hfinite : (𝔼 z ∈ W, (g z.1 z.2)^2) ≤ 1 := by
    rw [← expect_const hW (1 : ℝ)]
    refine expect_le_expect fun z _ => ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg z.1 z.2) 2
  have hsquared : (𝔼 z ∈ W, (R z)^2) ≤ ε := by
    unfold W
    rw [expect_product]
    have h := private_fresh_order_product X U Y V hU hV
      (fun π ρ U V => (Next (π • X) U (ρ • Y) V-Ref (π • X) (ρ • Y))^2)
      (fun π η hη ρ _ _ => by rw [exposed_perm_finset π η Subset.rfl hη])
      (fun ρ η hη π _ _ => by rw [exposed_perm_finset ρ η Subset.rfl hη])
    rw [h]
    simp only [perm_finset_complement]
    rw [← Fintype.expect_const (ι := Equiv.Perm (Fin m)) ε]
    refine expect_le_expect fun π _ => ?_
    rw [expect_comm,← Fintype.expect_const (ι := Equiv.Perm (Fin N)) ε]
    refine expect_le_expect fun ρ _ => ?_
    apply herr
    · rw [slice,mem_powersetCard,Finset.card_smul_finset,hX]
      exact ⟨subset_univ _,rfl⟩
    · rw [slice,mem_powersetCard,Finset.card_smul_finset,hY]
      exact ⟨subset_univ _,rfl⟩
  have hCS := expect_mul_sq_le_sq_mul_sq W (fun z => g z.1 z.2) R
  have hpos : 0 ≤ ε := by positivity
  exact (Real.le_sqrt (abs_nonneg _) hpos).mpr (by
    rw [sq_abs]
    exact hCS.trans (((mul_le_mul_of_nonneg_right hfinite
      (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)).trans hsquared))

end WindowTree
