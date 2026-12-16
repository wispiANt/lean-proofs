module

public import Dow.Color
public import Dow.Period

@[expose] public section

/-! Adding a choice of mask to each subset sum. The mask saves a factor r
in the support bound, which matters when the degree grows. -/
open Finset
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma masked_unique (v : G → G) (E : G → Finset G) (M S : Finset G)
    (hd : ∀ i ∈ S, 3 * #(E i) ≤ 4 * loss (E i) (v i))
    (hm : ∀ i ∈ S, ∀ a ∈ M, 4 * loss (E i) a ≤ #(E i))
    (hw : ∀ T ⊆ S, T.Nonempty →
      ∃ i ∈ T, 4 * (∑ j ∈ T.erase i, loss (E i) (v j)) < #(E i)) :
    ∀ T ⊆ S, ∀ A ⊆ T, ∀ B ⊆ T, ∀ a ∈ M, ∀ b ∈ M,
      a + ∑ j ∈ A, v j = b + ∑ j ∈ B, v j → A = B ∧ a = b := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht A hA B hB a ha b hb he
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp_all
    obtain ⟨i, hi, hi'⟩ := hw T ht hT
    have cross (U V : Finset G) (hu : U ⊆ T.erase i) (hv : V ⊆ T.erase i)
        (x y : G) (hx : x ∈ M) (hy : y ∈ M)
        (heq : x + (v i + ∑ j ∈ U, v j) = y + ∑ j ∈ V, v j) : False := by
      have hc := cost_sub (loss (E i)) (loss_zero _) (loss_neg _) (loss_add _)
        v (T.erase i) V U hv hu
      have h := loss_add (E i) (y + -x) ((∑ j ∈ V, v j) - ∑ j ∈ U, v j)
      rw [show y + -x + ((∑ j ∈ V, v j) - ∑ j ∈ U, v j) = v i by
        linear_combination (norm := abel) -heq] at h
      have h' := loss_add (E i) y (-x)
      rw [loss_neg] at h'
      have := hd i (ht hi)
      have := hm i (ht hi) x hx
      have := hm i (ht hi) y hy
      omega
    have hrec := ih _ (erase_ssubset hi) ((erase_subset _ _).trans ht)
    have h₁ := erase_subset_erase i hA
    have h₂ := erase_subset_erase i hB
    by_cases ia : i ∈ A
    · rw [← add_sum_erase A v ia] at he
      by_cases ib : i ∈ B
      · rw [← add_sum_erase B v ib, add_left_comm a, add_left_comm b] at he
        obtain ⟨e,f⟩ := hrec _ h₁ _ h₂ _ ha _ hb (add_left_cancel he)
        exact ⟨by simpa [ia,ib] using congrArg (insert i) e, f⟩
      · rw [erase_eq_of_notMem ib] at h₂
        exact (cross _ _ h₁ h₂ _ _ ha hb he).elim
    · rw [erase_eq_of_notMem ia] at h₁
      by_cases ib : i ∈ B
      · rw [← add_sum_erase B v ib] at he
        exact (cross _ _ h₂ h₁ _ _ hb ha he.symm).elim
      · rw [erase_eq_of_notMem ib] at h₂
        exact hrec _ h₁ _ h₂ _ ha _ hb he

lemma masked_bound [Fintype G] (v : G → G) (E : G → Finset G) (M S X : Finset G)
    (hx : X.Nonempty)
    (hd : ∀ i ∈ S, 3 * #(E i) ≤ 4 * loss (E i) (v i))
    (hm : ∀ i ∈ S, ∀ a ∈ M, 4 * loss (E i) a ≤ #(E i))
    (hw : ∀ T ⊆ S, T.Nonempty →
      ∃ i ∈ T, 4 * (∑ j ∈ T.erase i, loss (E i) (v j)) < #(E i))
    (hs : ∀ a ∈ M, 2 * (loss X a + ∑ i ∈ S, loss X (v i)) ≤ #X) :
    #M * 2^#S ≤ 2 * #X := by
  let f : G × Finset G → G := fun z => z.1 + ∑ i ∈ z.2, v i
  rw [← card_powerset, ← card_product]
  have hfi : Set.InjOn f ↑(M ×ˢ S.powerset) := by
    rintro ⟨a,A⟩ ha ⟨b,B⟩ hb he
    simp only [mem_coe, mem_product, mem_powerset] at ha hb
    obtain ⟨e,g⟩ := masked_unique v E M S hd hm hw S (Subset.refl _) A ha.2 B hb.2 a ha.1 b hb.1 he
    exact Prod.ext g e
  rw [← card_image_of_injOn hfi]
  apply card_le_of_half_loss X _ hx
  intro t ht
  obtain ⟨⟨a,A⟩,ha,rfl⟩ := mem_image.mp ht
  simp only [mem_product, mem_powerset] at ha
  exact le_trans (Nat.mul_le_mul_left _ ((loss_add X a _).trans
    (Nat.add_le_add le_rfl ((loss_sum X A v).trans (sum_le_sum_of_subset ha.2))))) (hs a ha.1)

end Dow
