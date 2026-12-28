module

public import Joined.FieldDeletionStep
public import Joined.Inclusion

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- The deletion drift in §24.3 and §24.4 is diagonal in the slice
degree decomposition, with the exact coefficient including restorations. -/
theorem field_deletion_degree_drift {n k j : ℕ} (hk : 0 < k) (hn : k < n)
    (g : Row n → ℝ) (hg : Last.Level (univ : Row n) k j g)
    (X : Row n) (hX : X ∈ slice n k) :
    (𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, g (insert y (X.erase x)))-g X)) =
      -((j : ℝ)*(n-j+1)/((k : ℝ)*(n-k+1)))*g X := by
  have hCard := (mem_powersetCard.mp hX).2
  have hOut : Xᶜ.card = n-k := by rw [card_compl,Fintype.card_fin,hCard]
  have h := Last.level_b (I := (univ : Row n)) hk (by simpa using hn) hg X hX
  rw [Last.exchMean,show univ \ X = Xᶜ from rfl,card_univ,Fintype.card_fin,hCard,hOut] at h
  have hDen : (0 : ℝ) < (k : ℝ)*(n-k) := by
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn : (k : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hk₀ (sub_pos.mpr hkn)
  rw [Nat.cast_sub hn.le] at h
  have hSum := (div_eq_iff hDen.ne').mp h
  rw [field_deletion_drift,hCard,hOut,Nat.cast_sub hn.le]
  simp_rw [rightShift,sum_sub_distrib,sum_const,nsmul_eq_mul,hOut,hCard,Nat.cast_sub hn.le]
  rw [hSum]
  have hkn : (k : ℝ) < n := by exact_mod_cast hn
  have hPlus : 0 < (n : ℝ)-k+1 := by linarith
  field_simp [(sub_pos.mpr hkn).ne', hPlus.ne']
  <;> ring

private theorem level_of_res_mem {α : Type*} [DecidableEq α] {I : Finset α} {k j : ℕ}
    {g : Finset α → ℝ} (hg : res I k g ∈ Last.Lev.L I k j) : Last.Level I k j g := by
  obtain ⟨⟨w,hw⟩,ho⟩ := mem_level hg
  refine ⟨⟨w,fun X hX => (ext_res g hX).symm.trans (hw X hX)⟩,?_⟩
  intro J hJ hJi
  exact (sum_congr rfl (fun X hX => (ext_res g (mem_filter.mp hX).1).symm)).trans
    (ho J hJ hJi)

/-- The containment field has the same degree as its hidden test. -/
theorem containing_field_preserves_degree {α : Type*} [DecidableEq α]
    {I : Finset α} {k l j : ℕ} (hkl : k ≤ l) (hl : l ≤ I.card)
    (g : Finset α → ℝ) (hg : Last.Level I l j g) :
    Last.Level I k j (WindowSlices.inclusionAdjoint I l g) := by
  let gc := fun Y => g (I \ Y)
  have hres : res I (I.card-l) gc = D I (I.card-l) l (res I l g) := by
    rw [D_res]
    apply res_congr
    intro Y hY
    have hY' := mem_powersetCard.mp hY
    have hc : (I \ Y).card = l := by rw [card_sdiff_of_subset hY'.1,hY'.2]; omega
    rw [dis_apply,← hc,powersetCard_self,expect_singleton]
  have hc : Last.Level I (I.card-l) j gc := by
    apply level_of_res_mem
    rw [hres]
    exact WindowSlices.disjoint_preserves_degree (by omega) (level_mem hg)
  apply level_of_res_mem
  have hd : res I k (WindowSlices.inclusionAdjoint I l g) =
      res I k (Last.disMean I (I.card-l) gc) := by
    apply res_congr
    intro X hX
    exact WindowSlices.inclusionAdjoint_complement (mem_powersetCard.mp hX).1 hl g
  rw [hd,Last.disMean_eq,← D_res]
  exact WindowSlices.disjoint_preserves_degree (by omega) (level_mem hc)

/-- The geometric smoothing of a containing field and its normalized
deletion drift hold simultaneously on each hidden degree. -/
theorem containing_field_degree_drift_norm {n k l j : ℕ}
    (hk : 0 < k) (hn : k < n) (hkl : k ≤ l) (hl : l ≤ n)
    (g : Row n → ℝ) (hg : Last.Level (univ : Row n) l j g) :
    let F := WindowSlices.inclusionAdjoint (univ : Row n) l g
    Last.Lev.ms (univ : Row n) k (fun X =>
      𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, F (insert y (X.erase x)))-F X)) ≤
    ((j : ℝ)*(n-j+1)/((k : ℝ)*(n-k+1)))^2 *
      ((k : ℝ)/l)^j * Last.Lev.ms (univ : Row n) l g := by
  intro F
  have hL : l ≤ (univ : Row n).card := by simpa using hl
  have hF : Last.Level (univ : Row n) k j F := containing_field_preserves_degree hkl hL g hg
  have hS := WindowSlices.inclusion_adjoint_multiplier hkl hL hg
  have hNorm : 0 ≤ Last.Lev.ms (univ : Row n) l g := by
    rw [Last.Lev.ms_apply]
    exact expect_nonneg fun _ _ => sq_nonneg _
  have hK : Last.Lev.ms (univ : Row n) k F ≤ ((k : ℝ)/l)^j * Last.Lev.ms (univ : Row n) l g := by
    rw [hS]
    exact mul_le_mul_of_nonneg_right
      (WindowSlices.inclusion_multiplier_le hkl hL) hNorm
  rw [Last.Lev.ms_apply]
  have hd (X : Row n) (hX : X ∈ slice n k) := field_deletion_degree_drift hk hn F hF X hX
  unfold slice at hd
  rw [expect_congr rfl (fun X hX => congrArg (fun x : ℝ => x^2) (hd X hX))]
  simp only [neg_mul,mul_pow,neg_sq,← mul_expect]
  rw [← Last.Lev.ms_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)

end WindowRanks
