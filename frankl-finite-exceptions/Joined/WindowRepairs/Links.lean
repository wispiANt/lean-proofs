module

public import Joined.Inclusion
public import Joined.InteriorTargets
public import Joined.WindowRepairs.Step

@[expose] public section

/-! The mean over a pool of the squared density of an interior set among the rows of the pool:
2.10 for the low degrees and 2.4(b) for the others. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous Last.Lev WindowSlices
open scoped BigOperators InnerProductSpace

variable {N : ℕ}

private theorem ms_dis_le {j d l : ℕ} {m : ℕ} (hm : 0 < m) (hl : l = m*d) (hd : 0 < d)
    (hN : l ≤ N) (g : Row N → ℝ) :
    ms (univ : Row N) (N-l) (dis univ d g) ≤
      ‖(V (univ : Row N) d (j+1)).starProjection (res univ d g)‖^2/N.choose d+
        ((1:ℝ)/m)^(j+1)*ms univ d g := by
  classical
  have hdl : d ≤ l := by rw [hl]; exact Nat.le_mul_of_pos_left d hm
  have hc : (univ : Row N).card = N := by simp
  let f := res (univ : Row N) d g
  let P := (V (univ : Row N) d (j+1)).starProjection f
  rw [ms_dis (by rw [hc]; omega),ms_split,hc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change _ ≤ ‖P‖^2+_
  rw [norm_split P,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht : tsq d (N-l) N i ≤ ((1:ℝ)/m)^i := by
    have h := inclusion_multiplier_le (m := N) (k := d) (l := l) (i := i) hdl hN
    have he : tsq d (N-l) N i = (d.descFactorial i:ℝ)*(N-l).descFactorial i/
        ((l.descFactorial i:ℝ)*(N-d).descFactorial i) := by
      unfold tsq cf
      rw [show N-(N-l) = l by omega]
      field_simp
    rw [he]
    refine h.trans_eq ?_
    rw [hl]; push_cast
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    congr 1; field_simp
  have hm₁ : ((1:ℝ)/m) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have hm₀ : (0:ℝ) ≤ 1/m := by positivity
  have hsq : 0 ≤ ‖pr (univ : Row N) d i f‖^2 := sq_nonneg _
  change _*‖pr (univ : Row N) d i f‖^2 ≤ _+_*‖pr (univ : Row N) d i f‖^2
  rcases Nat.lt_or_ge i (j+1) with hi | hi
  · have hp : pr (univ : Row N) d i P = pr (univ : Row N) d i f := by
      have h₀ : pr (univ : Row N) d i (f-P) = 0 := by
        have ho : f-P ∈ (V (univ : Row N) d (j+1))ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal f
        have hz (a : ℕ) (ha : a ≤ j+1) :
            (V (univ : Row N) d a).starProjection (f-P) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff _).mpr
            (Submodule.orthogonal_le (V_mono ha) ho)
        rw [pr_apply,hz _ hi,hz _ (by omega),sub_zero]
      rw [map_sub,sub_eq_zero] at h₀
      exact h₀.symm
    rw [hp]
    have h₁ : tsq d (N-l) N i ≤ 1 := ht.trans (pow_le_one₀ hm₀ hm₁)
    nlinarith [mul_nonneg (pow_nonneg hm₀ (j+1)) hsq]
  · have h₁ : tsq d (N-l) N i ≤ ((1:ℝ)/m)^(j+1) := ht.trans (pow_le_pow_of_le_one hm₀ hm₁ hi)
    nlinarith [mul_le_mul_of_nonneg_right h₁ hsq,sq_nonneg ‖pr (univ : Row N) d i P‖]

/-- The mean of the squared density in a pool is a mean over complements. -/
private theorem pool_square {l d : ℕ} (hl : l ≤ N) (g : Row N → ℝ) :
    rowAvg l (univ : Row N) (fun U => (rowAvg d U g)^2) =
      ms (univ : Row N) (N-l) (dis univ d g) := by
  classical
  rw [ms_apply]
  change _ = realExpect _ _
  unfold realExpect
  rw [expect_eq_sum_div_card,rowAvg_eq,card_powersetCard,card_univ,Fintype.card_fin,
    Nat.choose_symm hl]
  refine congrArg (· / (N.choose l:ℝ)) ?_
  refine sum_bij' (fun U _ => univ \ U) (fun U _ => univ \ U) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hU).2]; simp⟩
  · intro U hU
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hU).2]; simp; omega⟩
  · intro U _; simp
  · intro U _; simp
  · intro U _
    rw [dis_apply,Finset.sdiff_sdiff_eq_self (subset_univ U),expect_eq_sum_div_card]
    rfl

/-- The density of `A` in `B` for rows of size `d`. -/
noncomputable def dens (d : ℕ) (A : Family N) : ℝ := rowAvg d univ fun X => ind (X ∈ A)

theorem dens_eq {d : ℕ} {A : Family N} (hA : A ⊆ slice N d) :
    dens d A = (A.card:ℝ)/N.choose d := by
  classical
  unfold dens ind
  rw [rowAvg_eq,card_univ,Fintype.card_fin]
  have h : ∑ X ∈ powersetCard d (univ : Row N),(if X ∈ A then (1:ℝ) else 0) = A.card := by
    rw [sum_boole,filter_mem_eq_inter]
    exact congrArg (fun S : Family N => (S.card:ℝ)) (inter_eq_right.mpr hA)
  exact congrArg (· / (N.choose d:ℝ)) (by convert h)

/-- 18.5, step 5, and 18.6, step 2: for a subset `A` of the `j`-interior of `D`, the squared
density of `A` in a pool of `m` rows is `≤ C|D|^{1+c}+m^{-j-1}|A|` in the mean. -/
theorem link_square : ∀ j : ℕ, 0 < j → ∃ (C c : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧
    ∀ (N d m : ℕ), k₀ ≤ d → 0 < d → d+d ≤ N → 0 < m → m*d ≤ N →
    ∀ A D : Family N, D ⊆ slice N d →
      A ⊆ sliceInterior (univ : Row N) d j D →
      rowAvg (m*d) univ (fun U => (rowAvg d U fun X => ind (X ∈ A))^2) ≤
        C*(dens d D)^(1+c)+((1:ℝ)/m)^(j+1)*dens d A := by
  classical
  intro j hj
  obtain ⟨C,c,k₀,hC,hc,h⟩ := interior_projection_target j hj
  refine ⟨C,c,k₀,hC,hc,?_⟩
  intro N d m hd hd₀ h₂ hm hmd A D hD hA
  have hA' : A ⊆ slice N d := fun X hX => by
    have h := hA hX
    simp only [sliceInterior,mem_filter] at h
    exact h.1
  have hg : (fun X : Row N => ind (X ∈ A)) = interiorFamilyIndicator A := by
    funext X; unfold ind interiorFamilyIndicator; split_ifs <;> rfl
  rw [pool_square hmd,hg]
  refine (ms_dis_le (j := j) hm rfl hd₀ hmd _).trans (add_le_add ?_ ?_)
  · rw [dens_eq hD]
    convert h N d hd h₂ A D hD (by convert hA) using 3
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
    rw [dens_eq hA',ms_apply]
    change realExpect _ _ = _
    unfold realExpect
    rw [expect_eq_sum_div_card,card_powersetCard,card_univ,Fintype.card_fin]
    refine congrArg (· / (N.choose d:ℝ)) ?_
    have : ∀ X : Row N, interiorFamilyIndicator A X^2 = if X ∈ A then 1 else 0 := fun X => by
      unfold interiorFamilyIndicator; split_ifs <;> norm_num
    simp_rw [this]
    rw [sum_boole,filter_mem_eq_inter]
    exact congrArg (fun S : Family N => (S.card:ℝ)) (inter_eq_right.mpr hA')

end WindowRepairs
