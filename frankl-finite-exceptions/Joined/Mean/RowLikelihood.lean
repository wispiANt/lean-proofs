module

public import Joined.Mean.Projection
public import Joined.MergerPoolSampling

@[expose] public section

/-! §33.1, the likelihood of the observed chain of one row is square integrable, with a bound
that has no factor r. The chain is seen through its largest inside set `S₀`, its smallest
outside set `S₁` and its largest outside set `S₂`. The marks lie outside `S₀`, inside `S₁`
or outside `S₂`. -/

open Finset Window WindowTree LastTools
open scoped BigOperators Pointwise

namespace WindowMean

/-- Centered log weight of one cell statistic, exponential moment of order `s`. -/
theorem cell_mgf {n : ℕ} (S : Row n) (w : Fin n → ℝ) (ε osc s : ℝ) (j i : ℕ) (hs : 0 ≤ s)
    (hε : 0 < ε) (hosc : 0 ≤ osc) (hw : ∀ x, ε ≤ w x) (hwidth : ∀ x y, |w x - w y| ≤ osc)
    (hj : j + 1 ≤ n - S.card) (hi : i + 1 ≤ S.card) :
    let L := s * (j / (ε * (((n - S.card : ℕ) : ℝ) - j)) + i / (ε * ((S.card : ℝ) - i)))
    let ℓ := logCellLikelihood univ w j i
    (𝔼 ρ : Equiv.Perm (Fin n), Real.exp (s * (ℓ (ρ • S) - 𝔼 π : Equiv.Perm (Fin n), ℓ (π • S)))) ≤
      Real.exp (S.card * ((1 + Real.exp (L * osc) + L * osc) *
        (L^2 * (∑ x, (w x - 1)^2) / (n + 1 - S.card : ℕ)))) := by
  intro L ℓ
  have hS : S ∈ slice n S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have hk : S.card ≤ (univ : Row n).card := card_le_univ S
  have hj' : (j : ℝ) + 1 ≤ (n - S.card : ℕ) := by exact_mod_cast hj
  have hi' : (i : ℝ) + 1 ≤ S.card := by exact_mod_cast hi
  have hL : 0 ≤ L := by
    have h₁ : 0 < ((n - S.card : ℕ) : ℝ) - j := by linarith
    have h₂ : 0 < (S.card : ℝ) - i := by linarith
    positivity
  have h := subset_log_mgf univ S.card hk (fun T => s * ℓ T) w L osc hL hosc
    (fun x _ y _ => hwidth x y) (fun x hx y hy T hT => by
      rw [← mul_sub,abs_mul,abs_of_nonneg hs,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hs
      have := logCellLikelihood_exchange univ w ε S.card j i hε (fun x _ => hw x)
        (by simpa using hj) hi T hT hx hy
      simpa only [card_univ,Fintype.card_fin] using this)
  rw [card_univ,Fintype.card_fin] at h
  rw [uniform_permuted_row hS (fun T => ℓ T),
    uniform_permuted_row hS (fun T => Real.exp (s * (ℓ T - 𝔼 T ∈ slice n S.card, ℓ T)))]
  rw [smean_mul_left] at h
  simp only [← mul_sub] at h
  exact h

/-- Three centered statistics on a probability space. -/
theorem exp_three (a b c : ℝ) :
    Real.exp (2 * (a + b + c)) ≤ (Real.exp (6*a) + Real.exp (6*b) + Real.exp (6*c)) / 3 := by
  have h := convexOn_exp.map_sum_le (t := (univ : Finset (Fin 3))) (w := fun _ => (1/3 : ℝ))
    (p := ![6*a,6*b,6*c]) (by simp) (by simp) (by simp)
  simp only [Fin.sum_univ_three,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  congr 1; ring

/-- The positions of one row chain and of the marks. -/
structure RowCells {m N : ℕ} (S₀ M : Row m) (S₁ S₂ T : Row N) : Prop where
  marks : Disjoint M S₀
  nested : S₁ ⊆ S₂
  inner : T ⊆ S₁ ∪ S₂ᶜ

/-- A statistic of the chain: it does not see the labels outside the largest inside set, in
the smallest outside set or outside the largest one. -/
structure ChainFree {m N : ℕ} (S₀ : Row m) (S₁ S₂ : Row N)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin N) → ℝ) : Prop where
  inside : ∀ ρ, CellFree S₀ᶜ fun π => f π ρ
  inner : ∀ π, CellFree S₁ (f π)
  outer : ∀ π, CellFree S₂ᶜ (f π)

/-- The log likelihood of the chain, up to a constant. -/
noncomputable def chainLog {m N : ℕ} (S₀ M : Row m) (S₁ S₂ T : Row N) (w : Fin m → ℝ)
    (v : Fin N → ℝ) (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) : ℝ :=
  logCellLikelihood univ w M.card 0 (π • S₀) +
    logCellLikelihood univ v 0 (T ∩ S₁).card (ρ • S₁) +
    logCellLikelihood univ v (T ∩ S₂ᶜ).card 0 (ρ • S₂)

theorem es_zero' {n : ℕ} (S : Row n) (w : Fin n → ℝ) : es S w 0 = 1 := by simp [es]

theorem smul_compl' {n : ℕ} (ρ : Equiv.Perm (Fin n)) (S : Row n) : ρ • Sᶜ = univ \ ρ • S := by
  rw [← compl_eq_univ_sdiff,compl_eq_univ_sdiff,smul_finset_sdiff,smul_finset_univ,
    compl_eq_univ_sdiff]

/-- The design weight, seen by a statistic of the chain, is the likelihood of the chain. -/
theorem weight_chain {m N : ℕ} {S₀ M : Row m} {S₁ S₂ T : Row N} (hc : RowCells S₀ M S₁ S₂ T)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, ChainFree S₀ S₁ S₂ f →
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M, w x) * (∏ y ∈ ρ • T, v y) * f π ρ) =
      c * 𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        Real.exp (chainLog S₀ M S₁ S₂ T w v π ρ) * f π ρ := by
  have hM : M ⊆ S₀ᶜ := fun x hx => mem_compl.mpr fun h => disjoint_left.mp hc.marks hx h
  have h₁ : T ∩ S₁ ⊆ S₁ := inter_subset_right
  have h₂ : T ∩ S₂ᶜ ⊆ S₂ᶜ := inter_subset_right
  have hd : Disjoint (T ∩ S₁) (T ∩ S₂ᶜ) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact mem_compl.mp (mem_inter.mp hy).2 (hc.nested (mem_inter.mp hx).2)
  have hT : T = (T ∩ S₁) ∪ (T ∩ S₂ᶜ) := by rw [← inter_union_distrib_left,inter_eq_left.mpr hc.inner]
  have hd₀ : Disjoint S₁ S₂ᶜ := disjoint_left.mpr fun x hx hy => mem_compl.mp hy (hc.nested hx)
  set c₀ := (S₀ᶜ).card.choose M.card
  set c₁ := S₁.card.choose (T ∩ S₁).card
  set c₂ := (S₂ᶜ).card.choose (T ∩ S₂ᶜ).card
  have hc₀ : 0 < c₀ := Nat.choose_pos (card_le_card hM)
  have hc₁ : 0 < c₁ := Nat.choose_pos (card_le_card h₁)
  have hc₂ : 0 < c₂ := Nat.choose_pos (card_le_card h₂)
  refine ⟨1/(c₀*c₁*c₂),by positivity,?_⟩
  intro f hf
  have hprod (ρ : Equiv.Perm (Fin N)) : (∏ y ∈ ρ • T, v y) =
      (∏ y ∈ ρ • (T ∩ S₁), v y) * ∏ y ∈ ρ • (T ∩ S₂ᶜ), v y := by
    conv_lhs => rw [hT,smul_finset_union]
    refine prod_union (disjoint_left.mpr fun x hx hy => ?_)
    obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hx
    obtain ⟨b,hb,he⟩ := mem_smul_finset.mp hy
    exact disjoint_left.mp hd ha ((MulAction.injective ρ he) ▸ hb)
  have hexp (π ρ) : Real.exp (chainLog S₀ M S₁ S₂ T w v π ρ) =
      es (π • S₀ᶜ) w M.card * es (ρ • S₁) v (T ∩ S₁).card *
        es (ρ • S₂ᶜ) v (T ∩ S₂ᶜ).card := by
    simp only [chainLog,logCellLikelihood,es_zero',Real.log_one,add_zero,zero_add,Real.exp_add,
      ← smul_compl']
    rw [Real.exp_log (es_pos (fun x _ => hw x) (by rw [card_smul_finset]; exact card_le_card hM)),
      Real.exp_log (es_pos (fun x _ => hv x) (by rw [card_smul_finset]; exact card_le_card h₁)),
      Real.exp_log (es_pos (fun x _ => hv x) (by rw [card_smul_finset]; exact card_le_card h₂))]
  have hout (π) : (𝔼 ρ : Equiv.Perm (Fin N), (∏ y ∈ ρ • T, v y) * f π ρ) =
      𝔼 ρ : Equiv.Perm (Fin N), es (ρ • S₁) v (T ∩ S₁).card / c₁ *
        (es (ρ • S₂ᶜ) v (T ∩ S₂ᶜ).card / c₂ * f π ρ) := by
    calc
      _ = 𝔼 ρ : Equiv.Perm (Fin N), (∏ y ∈ ρ • (T ∩ S₁), v y) *
          ((∏ y ∈ ρ • (T ∩ S₂ᶜ), v y) * f π ρ) :=
        expect_congr rfl fun ρ _ => by rw [hprod]; ring
      _ = 𝔼 ρ : Equiv.Perm (Fin N), es (ρ • S₁) v (T ∩ S₁).card / c₁ *
          ((∏ y ∈ ρ • (T ∩ S₂ᶜ), v y) * f π ρ) :=
        cell_average S₁ _ h₁ v _ ((cellFree_smul (Or.inr (hd₀.mono_right h₂))
          fun Y => ∏ y ∈ Y, v y).mul (hf.inner π))
      _ = 𝔼 ρ : Equiv.Perm (Fin N), (∏ y ∈ ρ • (T ∩ S₂ᶜ), v y) *
          (es (ρ • S₁) v (T ∩ S₁).card / c₁ * f π ρ) :=
        expect_congr rfl fun ρ _ => by ring
      _ = 𝔼 ρ : Equiv.Perm (Fin N), es (ρ • S₂ᶜ) v (T ∩ S₂ᶜ).card / c₂ *
          (es (ρ • S₁) v (T ∩ S₁).card / c₁ * f π ρ) :=
        cell_average S₂ᶜ _ h₂ v _ ((cellFree_smul (Or.inr hd₀.symm)
          fun Y => es Y v (T ∩ S₁).card / c₁).mul (hf.outer π))
      _ = _ := expect_congr rfl fun ρ _ => by ring
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), (∏ x ∈ π • M, w x) *
        𝔼 ρ : Equiv.Perm (Fin N), es (ρ • S₁) v (T ∩ S₁).card / c₁ *
          (es (ρ • S₂ᶜ) v (T ∩ S₂ᶜ).card / c₂ * f π ρ) := by
      refine expect_congr rfl fun π _ => ?_
      rw [← hout π,mul_expect]
      exact expect_congr rfl fun ρ _ => by ring
    _ = 𝔼 π : Equiv.Perm (Fin m), es (π • S₀ᶜ) w M.card / c₀ *
        𝔼 ρ : Equiv.Perm (Fin N), es (ρ • S₁) v (T ∩ S₁).card / c₁ *
          (es (ρ • S₂ᶜ) v (T ∩ S₂ᶜ).card / c₂ * f π ρ) := by
      refine cell_average S₀ᶜ M hM w _ fun g hg π => ?_
      exact expect_congr rfl fun ρ _ => by rw [show f (π * g) ρ = f π ρ from hf.inside ρ g hg π]
    _ = _ := by
      rw [mul_expect]
      refine expect_congr rfl fun π _ => ?_
      rw [mul_expect,mul_expect]
      refine expect_congr rfl fun ρ _ => ?_
      rw [hexp]
      field_simp

/-- The change of a chain statistic under the design weight. -/
theorem chain_transfer {m N : ℕ} {S₀ M : Row m} {S₁ S₂ T : Row N} (hc : RowCells S₀ M S₁ S₂ T)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) (V : ℝ)
    (h₀ : let ℓ := logCellLikelihood univ w M.card 0
      (𝔼 π : Equiv.Perm (Fin m), Real.exp (6 * (ℓ (π • S₀) - 𝔼 π : Equiv.Perm (Fin m), ℓ (π • S₀)))) ≤ Real.exp V)
    (h₁ : let ℓ := logCellLikelihood univ v 0 (T ∩ S₁).card
      (𝔼 π : Equiv.Perm (Fin N), Real.exp (6 * (ℓ (π • S₁) - 𝔼 π : Equiv.Perm (Fin N), ℓ (π • S₁)))) ≤ Real.exp V)
    (h₂ : let ℓ := logCellLikelihood univ v (T ∩ S₂ᶜ).card 0
      (𝔼 π : Equiv.Perm (Fin N), Real.exp (6 * (ℓ (π • S₂) - 𝔼 π : Equiv.Perm (Fin N), ℓ (π • S₂)))) ≤ Real.exp V)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin N) → ℝ) (hf : ChainFree S₀ S₁ S₂ f) (a : ℝ) :
    |(𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M, w x) * (∏ y ∈ ρ • T, v y) * f π ρ) /
      ((𝔼 π : Equiv.Perm (Fin m), ∏ x ∈ π • M, w x) *
        (𝔼 ρ : Equiv.Perm (Fin N), ∏ y ∈ ρ • T, v y)) -
        𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), f π ρ| ≤
      Real.sqrt (Real.exp V - 1) * Real.sqrt
        (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), (f π ρ - a)^2) := by
  obtain ⟨c,hc₀,hweight⟩ := weight_chain hc w v hw hv
  let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
  let e₀ := 𝔼 π : Equiv.Perm (Fin m), logCellLikelihood univ w M.card 0 (π • S₀)
  let e₁ := 𝔼 π : Equiv.Perm (Fin N), logCellLikelihood univ v 0 (T ∩ S₁).card (π • S₁)
  let e₂ := 𝔼 π : Equiv.Perm (Fin N), logCellLikelihood univ v (T ∩ S₂ᶜ).card 0 (π • S₂)
  let g₀ (x : Ω) := logCellLikelihood univ w M.card 0 (x.1 • S₀) - e₀
  let g₁ (x : Ω) := logCellLikelihood univ v 0 (T ∩ S₁).card (x.2 • S₁) - e₁
  let g₂ (x : Ω) := logCellLikelihood univ v (T ∩ S₂ᶜ).card 0 (x.2 • S₂) - e₂
  let L (x : Ω) := g₀ x + g₁ x + g₂ x
  let μ : Ω → ℝ := fun _ => 1 / Fintype.card Ω
  have hcard : (0:ℝ) < Fintype.card Ω := by positivity
  have hμ (u : Ω → ℝ) : (∑ x, μ x * u x) = 𝔼 π, 𝔼 ρ, u (π,ρ) := by
    rw [← mul_sum,one_div_mul_eq_div,← Fintype.expect_eq_sum_div_card,← univ_product_univ,
      expect_product]
  have hfst (u : Equiv.Perm (Fin m) → ℝ) : (𝔼 π, 𝔼 _ρ : Equiv.Perm (Fin N), u π) = 𝔼 π, u π :=
    expect_congr rfl fun π _ => expect_const univ_nonempty _
  have hsnd (u : Equiv.Perm (Fin N) → ℝ) : (𝔼 _π : Equiv.Perm (Fin m), 𝔼 ρ, u ρ) = 𝔼 ρ, u ρ :=
    expect_const univ_nonempty _
  have hzero {n : ℕ} (u : Equiv.Perm (Fin n) → ℝ) : (𝔼 π, (u π - 𝔼 π, u π)) = 0 := by
    rw [expect_sub_distrib,expect_const univ_nonempty,sub_self]
  have hnorm : ∑ x, μ x = 1 := by
    simp only [μ,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have hcenter : ∑ x, μ x * L x = 0 := by
    rw [hμ]
    simp only [L,g₀,g₁,g₂,expect_add_distrib]
    rw [hfst fun π => logCellLikelihood univ w M.card 0 (π • S₀) - e₀,
      hsnd fun π => logCellLikelihood univ v 0 (T ∩ S₁).card (π • S₁) - e₁,
      hsnd fun π => logCellLikelihood univ v (T ∩ S₂ᶜ).card 0 (π • S₂) - e₂]
    simp only [e₀,e₁,e₂,hzero,add_zero]
  have hmgf : (∑ x, μ x * Real.exp (2 * L x)) ≤ Real.exp V := by
    rw [hμ]
    refine (expect_le_expect fun π _ => expect_le_expect fun ρ _ =>
      exp_three (g₀ (π,ρ)) (g₁ (π,ρ)) (g₂ (π,ρ))).trans ?_
    simp only [← expect_div,expect_add_distrib]
    rw [hfst fun π => Real.exp (6 * (logCellLikelihood univ w M.card 0 (π • S₀) - e₀)),
      hsnd fun π => Real.exp (6 * (logCellLikelihood univ v 0 (T ∩ S₁).card (π • S₁) - e₁)),
      hsnd fun π => Real.exp (6 * (logCellLikelihood univ v (T ∩ S₂ᶜ).card 0 (π • S₂) - e₂))]
    dsimp only at h₀ h₁ h₂
    linarith
  have hlik := likelihood_second_moment univ μ L V (fun _ _ => by dsimp [μ]; positivity)
    hnorm hcenter hmgf
  set Λ := normalizedLikelihood univ μ L
  set Z := ∑ x, μ x * Real.exp (L x)
  have hZ : 0 < Z := sum_pos (fun x _ => mul_pos (by dsimp [μ]; positivity) (Real.exp_pos _))
    univ_nonempty
  have hlog (π ρ) : Real.exp (chainLog S₀ M S₁ S₂ T w v π ρ) =
      Real.exp (e₀+e₁+e₂) * Real.exp (L (π,ρ)) := by
    rw [← Real.exp_add]; congr 1
    simp only [chainLog,L,g₀,g₁,g₂]; ring
  have hall (u) (hu : ChainFree S₀ S₁ S₂ u) :
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M, w x) * (∏ y ∈ ρ • T, v y) * u π ρ) =
      c * Real.exp (e₀+e₁+e₂) * ∑ x : Ω, μ x * (Real.exp (L x) * u x.1 x.2) := by
    rw [hweight u hu,hμ,mul_assoc]
    congr 1
    rw [mul_expect]
    refine expect_congr rfl fun π _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun ρ _ => by rw [hlog]; ring
  have hone := hall (fun _ _ => 1) ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have hden : (𝔼 π : Equiv.Perm (Fin m), ∏ x ∈ π • M, w x) *
      (𝔼 ρ : Equiv.Perm (Fin N), ∏ y ∈ ρ • T, v y) = c * Real.exp (e₀+e₁+e₂) * Z := by
    simp only [mul_one] at hone
    rw [← hone,expect_mul]
    exact expect_congr rfl fun π _ => by rw [mul_expect]
  have hratio : (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M, w x) * (∏ y ∈ ρ • T, v y) * f π ρ) /
      ((𝔼 π : Equiv.Perm (Fin m), ∏ x ∈ π • M, w x) *
        (𝔼 ρ : Equiv.Perm (Fin N), ∏ y ∈ ρ • T, v y)) = ∑ x : Ω, μ x * (Λ x * f x.1 x.2) := by
    rw [hden,hall f hf,mul_div_mul_left _ _ (by positivity : c * Real.exp (e₀+e₁+e₂) ≠ 0),sum_div]
    refine sum_congr rfl fun x _ => ?_
    simp only [Λ,normalizedLikelihood]
    change _ = μ x * (Real.exp (L x) / Z * f x.1 x.2)
    ring
  have hmass : ∑ x, μ x * Λ x = 1 := by
    simp only [Λ,normalizedLikelihood,← mul_div_assoc,← sum_div]
    exact div_self hZ.ne'
  rw [hratio,← hμ fun x => f x.1 x.2,← hμ fun x => (f x.1 x.2 - a)^2]
  have hsplit : (∑ x, μ x * (Λ x * f x.1 x.2)) - ∑ x, μ x * f x.1 x.2 =
      ∑ x, μ x * ((Λ x - 1) * (f x.1 x.2 - a)) := by
    have : ∀ x, μ x * ((Λ x - 1) * (f x.1 x.2 - a)) = μ x * (Λ x * f x.1 x.2) -
        μ x * f x.1 x.2 - a * (μ x * Λ x) + a * μ x := fun x => by ring
    simp only [this,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [hmass,hnorm]; ring
  rw [hsplit]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => Real.sqrt (μ x) * |Λ x - 1|)
    (fun x => Real.sqrt (μ x) * |f x.1 x.2 - a|)
  have hμ₀ (x) : 0 ≤ μ x := by dsimp [μ]; positivity
  simp only [mul_pow,Real.sq_sqrt (hμ₀ _),sq_abs] at hcs
  refine (abs_sum_le_sum_abs _ _).trans ((le_of_eq ?_).trans (hcs.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlik) (Real.sqrt_nonneg _))))
  refine sum_congr rfl fun x _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hμ₀ x)]
  nth_rw 1 [← Real.mul_self_sqrt (hμ₀ x)]
  ring

end WindowMean
