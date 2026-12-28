module

public import Joined.PartitionHighBounds
public import Joined.SliceExtension
public import Joined.Tree.PoolDeletion

@[expose] public section

open Finset LastStretch LastTools WindowCompare
open scoped BigOperators

namespace WindowTree

private theorem avg_eq_expect (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) :
    avg V a f = 𝔼 X ∈ V.powersetCard a, f X := by
  rw [avg, expect_eq_sum_div_card, card_powersetCard]

private theorem partitionMean_eq_expect (V W : Finset ℕ) (k l : ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l f = 𝔼 X ∈ V.powersetCard k ×ˢ W.powersetCard l, f X.1 X.2 := by
  rw [expect_product, partitionMean]
  simp only [avg_eq_expect]

noncomputable def rejectionLinkLeft (V W : Finset ℕ) (k l x : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  partitionMean (V.erase x) W (k - 1) l (fun A => F (insert x A))

/-- High-link deletion in §25.1. The deleted row can be repaired by one
exchange in its first part. Unlike the exact-partition deletion rule,
this result allows a label with rejection link one. -/
theorem pool_delete_high_link {V W : Finset ℕ} {h k l x : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ V) (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hlink : 1/4 ≤ rejectionLinkLeft V W k l x F)
    (hdensity : partitionMean V W k l F ≤ 1/10000) :
    ∃ A ∈ (V.erase x).powersetCard (k-1), ∃ B ∈ W.powersetCard l,
      (∃ z ∈ V.erase x \ A, F (insert z A) B = 0) ∧
      partitionMean (V \ insert x A) (W \ B) k l F ≤
        partitionMean V W k l F - 1/(10*(h : ℝ)) := by
  classical
  let U := V.erase x
  let S := U.powersetCard (k-1) ×ˢ W.powersetCard l
  let δ := partitionMean V W k l F
  let μ := partitionMean U W k l F
  let Δ := rejectionLinkLeft V W k l x F
  let d (P : Finset ℕ × Finset ℕ) := partitionMean (V \ insert x P.1) (W \ P.2) k l F
  let fail (P : Finset ℕ × Finset ℕ) := ¬ ∃ z ∈ U \ P.1, F (insert z P.1) P.2 = 0
  have hF₀ (A B) : 0 ≤ F A B := by rcases hF A B with h | h <;> simp [h]
  have hF₁ (A B) : F A B ≤ 1 := by rcases hF A B with h | h <;> simp [h]
  have hδ₀ : 0 ≤ δ := partitionMean_nonneg hF₀
  have hU : U.card = h*k-1 := by rw [card_erase_of_mem hx, hV]
  have hhh : 2*k ≤ h*k := Nat.mul_le_mul_right k (by omega)
  have hkU : k ≤ U.card := by omega
  have hlW : l ≤ W.card := by rw [hW]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hr1 : (0 : ℝ) < (h : ℝ)-1 := by
    have := (show (4 : ℝ) ≤ h by exact_mod_cast hh)
    linarith
  have hsplit : δ = (1 / (h : ℝ)) * Δ + (1 - 1 / (h : ℝ)) * μ := by
    have htemp := avg_split (a := k-1) hx (by rw [Nat.sub_add_cancel hk, hV]; omega)
      (fun X => avg W l (F X))
    rw [Nat.sub_add_cancel hk, show (V.card : ℝ) = h*k by exact_mod_cast hV,
      Nat.cast_sub hk, Nat.cast_one, sub_add_cancel,
      show (k:ℝ)/(h*k) = 1/h by
        have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        field_simp] at htemp
    simpa [δ, Δ, μ, U, rejectionLinkLeft, partitionMean, mul_comm, add_comm] using htemp
  have hmean : μ ≤ δ - 1 / (5 * (h : ℝ)) := by
    have hdelta : (h : ℝ)*δ = Δ + (h-1)*μ := by
      have h' := congrArg (fun z : ℝ => (h : ℝ)*z) hsplit
      field_simp [hr.ne'] at h'
      nlinarith only [h']
    have hdrop : 1 / 5 ≤ Δ - δ := by linarith
    have hscale : 1 / (5 * (h : ℝ)) ≤ (Δ-δ) / ((h : ℝ)-1) := by
      rw [div_le_div_iff₀ (by positivity) hr1]
      nlinarith [mul_le_mul_of_nonneg_left hdrop (show 0 ≤ 5 * (h : ℝ) by positivity)]
    have hμ : μ = δ - (Δ - δ) / ((h : ℝ)-1) := by
      field_simp [hr1.ne']
      nlinarith only [hdelta]
    linarith
  have hne : S.Nonempty := nonempty_product.mpr
    ⟨powersetCard_nonempty.mpr ((Nat.sub_le k 1).trans hkU), powersetCard_nonempty.mpr hlW⟩
  have hvar₀ := partition_high_variance_capped hh hk hl le_rfl (Nat.sub_le k 1) le_rfl le_rfl
    (by omega : h*k-2 ≤ U.card) (by omega : h*l-2 ≤ W.card) F hF₀ hF₁
  have hd_eq (P : Finset ℕ × Finset ℕ) :
      V \ insert x P.1 = U \ P.1 := by
    ext z
    simp [U, and_assoc, and_left_comm, not_or]
  have hvar : (𝔼 P ∈ S, (d P - μ)^2) ≤ 64*δ / (h : ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have he : (𝔼 P ∈ S, (d P - μ)^2) =
        partitionMean U W (k-1) l (fun A B => (partitionMean (U \ A) (W \ B) k l F-μ)^2) := by
      unfold S
      rw [partitionMean_eq_expect]
      exact expect_congr rfl fun P _ => by simp only [d, hd_eq]
    rw [he, mul_comm]
    have hmδ : μ ≤ δ := hmean.trans (sub_le_self _ (by positivity))
    exact hvar₀.trans (by linarith)
  have hcurve :
      (𝔼 P ∈ S, 𝔼 z ∈ U \ P.1, F (insert z P.1) P.2) = μ := by
    unfold S
    rw [expect_product, expect_comm]
    have he (B : Finset ℕ) :
        (𝔼 A ∈ U.powersetCard (k-1), 𝔼 z ∈ U \ A, F (insert z A) B) =
          𝔼 A ∈ U.powersetCard k, F A B := by
      have hh' : k-1+1 ≤ U.card := by omega
      simpa only [smean, Nat.sub_add_cancel hk] using
        (smean_extend hh' (fun A => F A B))
    rw [expect_congr rfl (fun B _ => he B), expect_comm, ← expect_product', ← partitionMean_eq_expect]
  have hp : (𝔼 P ∈ S, if fail P then (1 : ℝ) else 0) ≤ 2 * δ := by
    calc
      _ ≤ 𝔼 P ∈ S, 𝔼 z ∈ U \ P.1, F (insert z P.1) P.2 := by
        refine expect_le_expect fun P hP => ?_
        by_cases hpf : fail P
        · rw [ite_eq_left hpf]
          obtain ⟨hA, _⟩ := mem_product.mp hP
          obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hA
          have hpos : (U \ P.1).Nonempty := by
            apply card_pos.mp
            rw [card_sdiff_of_subset hsub, hsize]
            omega
          have hh' (z : ℕ) (hz : z ∈ U \ P.1) : F (insert z P.1) P.2 = 1 :=
            (hF _ _).resolve_left (fun hz' => hpf ⟨z, hz, hz'⟩)
          rw [expect_congr rfl hh', expect_const hpos]
        · rw [ite_eq_right hpf]
          exact expect_nonneg fun z _ => hF₀ _ _
      _ = μ := hcurve
      _ ≤ _ := by linarith [le_of_lt (one_div_pos.mpr (show 0 < 5*(h : ℝ) by positivity))]
  let w (_ : Finset ℕ × Finset ℕ) := (S.card : ℝ)⁻¹
  have hw : ∑ P ∈ S, w P = 1 := by
    have hz : (S.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
    simp [w, nsmul_eq_mul, hz]
  have hp' : (∑ P ∈ S.filter fail, w P) ≤ 2*δ := by
    calc
      _ = ((S.filter fail).card : ℝ) / S.card := by
        simp [w, nsmul_eq_mul, div_eq_mul_inv]
      _ = 𝔼 P ∈ S, if fail P then 1 else 0 := by
        rw [expect_eq_sum_div_card, sum_boole]
      _ ≤ _ := hp
  have hv' : (∑ P ∈ S, w P * (d P - μ)^2) ≤ 64*δ/(h : ℝ)^2 := by
    simp only [w]
    rw [← mul_sum, ← div_eq_inv_mul, ← expect_eq_sum_div_card]
    exact hvar
  obtain ⟨P, hP, hrepair, hd⟩ := deletion_candidate S w d fail (h : ℝ) δ μ hr hdensity
    (fun _ _ => by positivity) hw hmean hp' hv'
  obtain ⟨ha,hb⟩ := mem_product.mp hP
  exact ⟨P.1, ha, P.2, hb, not_not.mp hrepair, hd⟩

end WindowTree
