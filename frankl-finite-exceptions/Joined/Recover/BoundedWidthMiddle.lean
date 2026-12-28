module

public import Joined.Recover.BoundedWidthPrice

@[expose] public section

open Finset Diffuse

namespace Window.Recover

theorem prefixCount_add_middle {n : ℕ} (X : Row n) (L y : ℕ) :
    Window.prefixCount (L+y) X = Window.prefixCount L X+
      (X.filter fun k => L ≤ k.val ∧ k.val < L+y).card := by
  rw [← countPrefix_eq_window,← countPrefix_eq_window]
  unfold countPrefix
  have hset : X.filter (fun k => k.val < L+y) =
      X.filter (fun k => k.val < L) ∪ X.filter (fun k => L ≤ k.val ∧ k.val < L+y) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hX,hLt⟩
      by_cases hx : x.val < L
      · exact Or.inl ⟨hX,hx⟩
      · exact Or.inr ⟨hX,Nat.le_of_not_lt hx,hLt⟩
    · rintro (⟨hX,hx⟩ | ⟨hX,_,hLt⟩)
      · exact ⟨hX,hx.trans_le (Nat.le_add_right _ _)⟩
      · exact ⟨hX,hLt⟩
  rw [hset,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  exact (not_le_of_gt (mem_filter.mp hx).2) (mem_filter.mp hy).2.1

/-- At a middle cut, the exact affine part interpolates the two end
excesses. The zero sum of Gaussian vectors removes the bridge term. -/
theorem bounded_width_middle_interpolation (a : Parameters) (X : Fin a.r → Row a.n)
    {L R M : ℕ} (hLR : L < R) (hDim : M = R-L) {σ H : ℝ}
    (g : Fin a.r → Vec M) (hg : ∑ i, g i = 0)
    (hMid : ∀ i y, y ≤ M →
      σ*inner ℝ (prefixVec M y) (g i)-H ≤
        ((X i).filter (fun k => L ≤ k.val ∧ k.val < L+y)).card -
          (((X i).filter (fun k => L ≤ k.val ∧ k.val < R)).card : ℝ)*y/(M : ℕ))
    (v : ℕ) (hvL : L ≤ v) (hvR : v ≤ R) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1,
      (1-q)*witnessExcess a X L+q*witnessExcess a X R-(a.r : ℝ)*H ≤ witnessExcess a X v := by
  subst M
  let M := R-L
  let y := v-L
  let q := (y : ℝ)/M
  have hy : y ≤ M := Nat.sub_le_sub_right hvR L
  have hMp : (0 : ℝ) < M := by exact_mod_cast Nat.sub_pos_of_lt hLR
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [q]; positivity,
    (div_le_one hMp).mpr (by exact_mod_cast hy)⟩
  let c (i : Fin a.r) := ((X i).filter (fun k => L ≤ k.val ∧ k.val < R)).card
  let d (i : Fin a.r) := ((X i).filter (fun k => L ≤ k.val ∧ k.val < L+y)).card
  have hM : L+M=R := Nat.add_sub_of_le hLR.le
  have hv : L+y=v := Nat.add_sub_of_le hvL
  have hRb (i : Fin a.r) : Window.prefixCount R (X i) = Window.prefixCount L (X i)+c i := by
    rw [← hM,prefixCount_add_middle,hM]
  have hVb (i : Fin a.r) : Window.prefixCount v (X i) = Window.prefixCount L (X i)+d i := by
    rw [← hv,prefixCount_add_middle]
  have hS := sum_le_sum (s := (univ : Finset (Fin a.r))) (fun i _ => hMid i y hy)
  change (∑ i, (σ*inner ℝ (prefixVec M y) (g i)-H)) ≤
    (∑ i, ((d i : ℝ)-(c i : ℝ)*y/M)) at hS
  simp only [mul_div_assoc, sum_sub_distrib,← mul_sum,← sum_mul,← inner_sum,hg,inner_zero_right,
    mul_zero,zero_sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hS
  have hqM : q*(M : ℝ)=y := by exact div_mul_cancel₀ _ hMp.ne'
  have hcR : (L : ℝ)+M=R := by exact_mod_cast hM
  have hvR' : (L : ℝ)+y=v := by exact_mod_cast hv
  refine ⟨q,hq,?_⟩
  unfold witnessExcess
  simp only [hRb,hVb,Nat.cast_add,sum_add_distrib]
  change -((a.r : ℝ)*H) ≤ (∑ i, (d i : ℝ))-(∑ i, (c i : ℝ))*q at hS
  have hl := mul_le_mul_of_nonneg_left (show (L : ℝ)+M ≤ R by rw [hcR]) hq.1
  have hr := mul_le_mul_of_nonneg_left (show (R : ℝ) ≤ L+M by rw [hcR]) hq.1
  nlinarith only [hS,hqM,hvR',hl,hr]

end Window.Recover
