module

public import PachTardos.Transitions

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I C : Finset α} {k : ℕ} {w : α → ℝ}

lemma pick_sum (D : Finset α → Finset α) (hD : ∀ T ∈ I.powersetCard k, D T ⊆ C)
    (f : α → ℝ) :
    ∑ x ∈ C, pick w I k D x * f x =
      (∑ T ∈ I.powersetCard k, ∑ x ∈ D T, wt w T / (D T).card * f x) / total w I k := by
  simp only [pick, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro T hT
  rw [← sum_subset (hD T hT) (f := fun x =>
    (if x ∈ D T then wt w T / ((D T).card : ℝ) else 0) * f x)
    (by intro x _ hx; simp [hx])]
  rw [sum_div]
  exact sum_congr rfl fun x hx => by simp [hx, div_mul_eq_mul_div]

lemma pick_one (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k ≤ I.card)
    (D : Finset α → Finset α) (hD : ∀ T ∈ I.powersetCard k, D T ⊆ C)
    (hn : ∀ T ∈ I.powersetCard k, 0 < ((D T).card : ℝ)) :
    ∑ x ∈ C, pick w I k D x = 1 := by
  have h := pick_sum (w := w) D hD (fun _ => 1)
  simp only [mul_one] at h
  rw [h, div_eq_iff (total_pos hw hk).ne', one_mul]
  refine sum_congr rfl ?_
  intro T hT
  have := hn T hT
  rw [sum_const, nsmul_eq_mul]
  field_simp

theorem down_one (hw : ∀ i ∈ I, 1 ≤ w i) (hC : C ∈ I.powersetCard (k+1)) :
    ∑ x ∈ C, down w I k C x = 1 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  have := card_le_card hs
  exact pick_one hw (by omega) (fun T => C \ T) (fun _ _ => sdiff_subset)
    (fun _ h => options_pos hc (mem_powersetCard.mp h).2)

theorem up_one (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card) (hC : C ∈ I.powersetCard k) :
    ∑ x ∈ I \ C, up w I k C x = 1 := by
  refine pick_one hw hk (fun E => E \ C) ?_ ?_
  · intro E hE x hx
    obtain ⟨he,hc⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp hE).1 he,hc⟩
  · exact fun _ h => options_pos (mem_powersetCard.mp h).2 (mem_powersetCard.mp hC).2

/-- Detailed balance tested against an arbitrary function on oriented edges. -/
theorem balance (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (f : Finset α → α → ℝ) :
    (∑ E ∈ I.powersetCard (k+1), wt w E *
      ∑ x ∈ E, down w I k E x * f (E.erase x) x) / total w I (k+1) =
    (∑ T ∈ I.powersetCard k, wt w T *
      ∑ x ∈ I \ T, up w I k T x * f T x) / total w I k := by
  have hl := total_pos hw hk.le
  have hu := total_pos hw (show k+1 ≤ I.card from hk)
  rw [div_eq_div_iff hu.ne' hl.ne', sum_mul, sum_mul]
  calc
    _ = ∑ q ∈ samples I k, joint w q * f (q.1.erase q.2.2) q.2.2 := by
      rw [samples, sum_sigma]
      refine sum_congr rfl ?_
      intro E _
      unfold down
      rw [pick_sum _ (fun _ _ => sdiff_subset), mul_assoc, div_mul_cancel₀ _ hl.ne', sum_sigma]
      simp only [joint, mul_sum, ← mul_assoc, ← mul_div_assoc]
    _ = ∑ q ∈ samples I k, joint w q * f q.2.1 q.2.2 :=
      exchange w (fun q => f q.2.1 q.2.2)
    _ = _ := by
      rw [samples, sum_sigma]
      simp only [sum_sigma]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro T _
      have hd : ∀ E ∈ I.powersetCard (k+1), E \ T ⊆ I \ T := by
        intro E hE x hx
        obtain ⟨he,ht⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨(mem_powersetCard.mp hE).1 he,ht⟩
      unfold up
      rw [pick_sum _ hd, mul_assoc, div_mul_cancel₀ _ hu.ne']
      simp only [joint, mul_sum, ← mul_assoc, ← mul_div_assoc]
      exact sum_congr rfl fun E _ => sum_congr rfl fun x _ => by rw [mul_comm (wt w E)]
end PT.Rank
