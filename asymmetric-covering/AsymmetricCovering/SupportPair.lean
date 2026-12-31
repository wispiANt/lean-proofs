module
public import AsymmetricCovering.SupportMean

/-! First and second moments of support labels. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {I H : Type} [DecidableEq I] [Fintype I] [AddCommGroup H] [Fintype H]
    (y : H) (s t : Finset I)

def marked (x : I → H) : ℝ := if ∑ i ∈ s, x i = y then 1 else 0

omit [Fintype I] [Fintype H] in
theorem marked_skip {i : I} (hi : i ∉ s) (x : I → H) (a : H) :
    marked y s (Function.update x i a) = marked y s x := by
  have h : ∑ j ∈ s, Function.update x i a j = ∑ j ∈ s, x j :=
    sum_congr rfl fun j hj => Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
  simp only [marked,h]

omit [Fintype I] in
theorem marked_step {i : I} (hi : i ∈ s) (x : I → H) :
    step i (marked y s) x = 1 / Fintype.card H := by
  let b := ∑ j ∈ s.erase i, x j
  have hh (a : H) : ∑ j ∈ s, Function.update x i a j = a + b := by
    rw [← add_sum_erase _ _ hi,Function.update_self]
    exact congrArg (a + ·) (sum_congr rfl fun j hj =>
      Function.update_of_ne (mem_erase.mp hj).1 _ _)
  have he (a : H) : marked y s (Function.update x i a) =
      if a = y - b then 1 else 0 := by simp [marked,hh,eq_sub_iff_add_eq]
  unfold step avg
  simp [he]

theorem marked_mean (hs : s.Nonempty) : avg (marked y s) = 1 / Fintype.card H := by
  obtain ⟨i,hi⟩ := hs
  rw [← avg_step i]
  simp only [funext (marked_step y s hi),avg_const]

theorem marked_pair (hs : s.Nonempty) (hc : s.card = t.card) (hn : s ≠ t) :
    avg (fun x => marked y s x * marked y t x) = (1 / (Fintype.card H : ℝ))^2 := by
  obtain ⟨i,ht,hi⟩ := not_subset.mp (show ¬t ⊆ s from
    fun h => hn (eq_of_subset_of_card_le h hc.le).symm)
  have h (x : I → H) : step i (fun z => marked y s z * marked y t z) x =
      1 / Fintype.card H * marked y s x := by
    unfold step
    simp_rw [marked_skip y s hi,avg_mul]
    rw [mul_comm]
    exact congrArg (· * marked y s x) (marked_step y t ht x)
  rw [← avg_step i,funext h,avg_mul,marked_mean y s hs,sq]

end
end AsymmetricCovering.Liu
