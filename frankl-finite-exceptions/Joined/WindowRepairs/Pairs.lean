module

public import Joined.ColourSlices
public import Joined.WindowRepairs.Links
public import Joined.WindowRepairs.Moments

@[expose] public section

/-! Two disjoint rows: 2.8 in the form of nested means. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ}

/-- 2.8 for two disjoint rows of the same size. -/
theorem two_exclusive {d : ℕ} (hd : 5*d ≤ N) (hN : 18432 ≤ N) {φ ψ : Row N → ℝ}
    (hφ : ∀ X, 0 ≤ φ X ∧ φ X ≤ 1) (hψ : ∀ X, 0 ≤ ψ X ∧ ψ X ≤ 1) :
    rowAvg d univ (fun X => φ X*rowAvg d (univ \ X) ψ) ≤
      2*(rowAvg d univ φ)^(3/4:ℝ)*(rowAvg d univ ψ)^(1/2:ℝ) := by
  classical
  have h := WindowCompare.exclusive_tests N 0 d 0 d 0 hd hd (by omega) (by omega)
    (Or.inl hN) (Or.inr (Or.inl rfl)) (fun X => φ X.1) (fun X => ψ X.1)
    (fun X => hφ _) (fun X => hψ _)
  have h₁ (χ : Row N → ℝ) :
      (𝔼 X ∈ productSlice N 0 d 0, χ X.1) = rowAvg d univ χ := by
    unfold productSlice
    rw [expect_product,rowAvg_smean]
    unfold LastTools.smean Window.slice
    exact expect_congr rfl fun X _ => by simp
  rw [h₁,h₁] at h
  refine le_trans (le_of_eq ?_) h
  have hs (Φ : Row N → Row N → ℝ) : ∑ XY ∈ disjointRowPairs N 0 d 0 d 0, Φ XY.1.1 XY.2.1 =
      ∑ X ∈ (univ : Row N).powersetCard d, ∑ Y ∈ (univ \ X).powersetCard d, Φ X Y := by
    rw [sum_sigma']
    refine sum_bij' (fun XY _ => ⟨XY.1.1,XY.2.1⟩) (fun Z _ => ((Z.1,∅),(Z.2,∅))) ?_ ?_ ?_ ?_ ?_
    · intro XY hXY
      obtain ⟨h₂,h₃⟩ := mem_filter.mp hXY
      obtain ⟨h₄,h₅⟩ := mem_product.mp h₂
      refine mem_sigma.mpr ⟨(mem_product.mp h₄).1,mem_powersetCard.mpr ⟨?_,
        (mem_powersetCard.mp (mem_product.mp h₅).1).2⟩⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp h₃.1 h hx⟩
    · rintro ⟨X,Y⟩ hZ
      obtain ⟨h₂,h₃⟩ := mem_sigma.mp hZ
      obtain ⟨h₄,h₅⟩ := mem_powersetCard.mp h₃
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h₂,by simp [Window.slice]⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h₅⟩,by simp [Window.slice]⟩⟩,?_,by simp⟩
      exact (disjoint_of_subset_left h₄ sdiff_disjoint).symm
    · intro XY _
      ext x
      · rfl
      · exact x.elim0
      · rfl
      · exact x.elim0
    · intro _ _; rfl
    · intro _ _; rfl
  have hcs : ((disjointRowPairs N 0 d 0 d 0).card:ℝ) =
      N.choose d*((N-d).choose d:ℕ) := by
    have h₂ := hs fun _ _ => 1
    rw [sum_const,nsmul_eq_mul,mul_one] at h₂
    rw [h₂]
    calc
      _ = ∑ _X ∈ (univ : Row N).powersetCard d, (((N-d).choose d:ℕ):ℝ) := by
        refine sum_congr rfl fun X hX => ?_
        obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hX
        rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_sdiff_of_subset h₃,h₄,
          card_univ,Fintype.card_fin]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  rw [expect_eq_sum_div_card,hs fun X Y => φ X*ψ Y,hcs,rowAvg_eq,card_univ,Fintype.card_fin,
    mul_comm (N.choose d:ℝ),← div_div,
    sum_div ((univ : Row N).powersetCard d) _ (((N-d).choose d:ℕ):ℝ)]
  refine congrArg (· / (N.choose d:ℝ)) (sum_congr rfl fun X hX => ?_)
  obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hX
  rw [rowAvg_eq,card_sdiff_of_subset h₃,h₄,card_univ,Fintype.card_fin,← mul_sum,mul_div_assoc]

end WindowRepairs
