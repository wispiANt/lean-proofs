module

public import Joined.Recover.StarBenchmark

@[expose] public section

open Finset LastStretch

namespace Window.Recover

private theorem star_singleton_mean (I : Finset ℕ) (f : Finset ℕ → ℝ) :
    avg I 1 f = (∑ x ∈ I, f {x}) / I.card := by
  classical
  rw [avg, powersetCard_one, Nat.choose_one_right]
  rw [sum_map]
  rfl

/-- At most the bad-label fraction contributes links larger than the
threshold link. In the reversed labeling these bad labels precede it. -/
theorem star_link_average (P b t k : ℕ) (ht : 0 < t)
    (G : Finset ℕ → Prop)
    (hshift : ∀ A ⊆ range P, ∀ x ∈ Ico P (P+b+t), ∀ y ∈ Ico P (P+b+t),
      y < x → G (insert x A) → G (insert y A))
    (ε : ℝ)
    (hbad : 0 < b → avg (range P) k (fun A => passRow G (insert P A)) ≤ 2*ε) :
    let β := avg (Ico P (P+b+t)) 1 (fun A => avg (range P) k (fun B => passRow G (A ∪ B)))
    let γ := avg (range P) k (fun A => passRow G (insert (P+b) A))
    β ≤ γ + ((b : ℝ)/(b+t))*(2*ε) := by
  classical
  let I := Ico P (P+b+t)
  let B := Ico P (P+b)
  let J := Ico (P+b) (P+b+t)
  let ℓ (x : ℕ) := avg (range P) k (fun A => passRow G (insert x A))
  have hI : I = B ∪ J := by
    ext x
    simp only [I,B,J,mem_Ico,mem_union]
    omega
  have hBJ : Disjoint B J := disjoint_left.mpr fun x hB hJ =>
    (not_le_of_gt (mem_Ico.mp hB).2) (mem_Ico.mp hJ).1
  have hB : B.card = b := by dsimp [B]; rw [Nat.card_Ico]; omega
  have hJ : J.card = t := by dsimp [J]; rw [Nat.card_Ico]; omega
  have hIc : I.card = b+t := by rw [hI,card_union_of_disjoint hBJ,hB,hJ]
  have hP : P ∈ I := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hPb : P+b ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
  have hm {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) (hxy : y ≤ x) : ℓ x ≤ ℓ y := by
    apply avg_mono
    intro A hA _
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · by_cases h : G (insert x A)
      · unfold passRow
        rw [ite_eq_left h,ite_eq_left (hshift A hA x hx y hy hlt h)]
      · unfold passRow
        rw [ite_eq_right h]
        split_ifs <;> norm_num
  have hsumB : ∑ x ∈ B, ℓ x ≤ (b : ℝ)*(2*ε) := by
    rw [← hB, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    have hxI : x ∈ I := mem_Ico.mpr ⟨h₁,by omega⟩
    exact (hm hxI hP h₁).trans (hbad (by omega))
  have hsumJ : ∑ x ∈ J, ℓ x ≤ (t : ℝ)*ℓ (P+b) := by
    rw [← hJ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    exact hm (mem_Ico.mpr ⟨by omega,h₂⟩) hPb h₁
  have hℓ : 0 ≤ ℓ (P+b) := avg_nonneg fun A _ _ => by
    by_cases h : G (insert (P+b) A) <;> simp [passRow,h]
  have hden : (0 : ℝ) < (b : ℝ)+t := by positivity
  change avg I 1 _ ≤ ℓ (P+b) + _
  rw [star_singleton_mean, hIc, Nat.cast_add, div_le_iff₀ hden]
  simp only [singleton_union]
  change ∑ x ∈ I, ℓ x ≤ _
  rw [hI,sum_union hBJ]
  have hE : (ℓ (P+b) + ((b : ℝ)/(b+t))*(2*ε))*(b+t) =
      ℓ (P+b)*(b+t) + b*(2*ε) := by field_simp
  rw [hE]
  nlinarith only [hsumB,hsumJ,mul_nonneg hℓ (Nat.cast_nonneg b)]

end Window.Recover
