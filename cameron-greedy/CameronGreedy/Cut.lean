module
public import CameronGreedy.Split
public import CameronGreedy.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CameronGreedy
open Finset Real
variable {n r : ℕ} (B : Finset (Point n r)) (S : Finset (Fin n))

theorem count_insert (i : Fin n) (hi : i ∉ S) :
    countIn B (insert i S) i = countIn B S i + 1 := by
  simp [countIn, filter_insert, card_insert_of_notMem, hi]

theorem count_erase (i : Fin n) (hi : i ∈ S) :
    countIn B (S.erase i)ᶜ i = countIn B Sᶜ i + 1 := by
  have e : (S.erase i)ᶜ = insert i Sᶜ := by
    ext j
    simp only [mem_compl, mem_erase, mem_insert]
    by_cases h : j = i <;> simp [h]
  rw [e, count_insert _ _ _ (by simpa)]

theorem majority (hn : S.card < Sᶜ.card) :
    ∃ i, countIn B S i < countIn B Sᶜ i := by
  by_contra! h
  let W := univ.image (column B)
  have total (T : Finset (Fin n)) :
      ∑ u ∈ W, (T.filter fun j => column B j = u).card = T.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    intro j _
    exact mem_image_of_mem _ (mem_univ _)
  apply hn.not_ge
  rw [← total S, ← total Sᶜ]
  apply sum_le_sum
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact h i

def Cut (s : ℝ) : Prop :=
  1 ≤ s ∧ ∀ i, s * countIn B S i ≤ (countIn B Sᶜ i : ℝ) + 1 ∧
    (countIn B Sᶜ i : ℝ) ≤ s * ((countIn B S i : ℝ) + 1)

def Best (x : Point n r) : Prop :=
  ∀ y : Point n r, order (sym n) (insert x B) ≤ order (sym n) (insert y B)

theorem find_cut (x : Point n r) (hr : 0 < r) (hn : 2*r < n) (h : Best B x) :
    ∃ s, Cut B x.val s := by
  let X := x.val
  have hx : X.card = r := x.property
  let f := fun i => ((countIn B Xᶜ i : ℝ) + 1) / (countIn B X i : ℝ)
  obtain ⟨a,ha,hmin⟩ := exists_min_image X f (card_pos.mp (hx.symm ▸ hr))
  let s := f a
  have pa : (0 : ℝ) < countIn B X a := by exact_mod_cast count_pos B X a ha
  have ps : 0 < s := by unfold s f; positivity
  have lo (i) : s * countIn B X i ≤ (countIn B Xᶜ i : ℝ) + 1 := by
    by_cases hi : 0 < countIn B X i
    · obtain ⟨j,hj⟩ := card_pos.mp hi
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      have k := hmin j hj
      unfold f at k
      rw [count_eq B X he, count_eq B Xᶜ he] at k
      exact (le_div_iff₀ (by exact_mod_cast hi : (0 : ℝ) < countIn B X i)).mp k
    rw [Nat.eq_zero_of_not_pos hi, Nat.cast_zero, mul_zero]
    positivity
  let T := X.erase a
  have ht : a ∉ T := notMem_erase _ _
  have ta : insert a T = X := insert_erase ha
  have eq : (size B T : ℝ) = s * size B X := by
    have k := ratio B T a ht
    rw [ta, show countIn B Tᶜ a = _ from count_erase B X a ha] at k
    unfold s f
    rw [div_mul_eq_mul_div, eq_div_iff pa.ne', mul_comm ((_ : ℝ) + 1)]
    exact_mod_cast k
  have upper (j) (hj : j ∈ Xᶜ) :
      (countIn B Xᶜ j : ℝ) ≤ s * ((countIn B X j : ℝ) + 1) := by
    have htx : T ⊆ X := erase_subset _ _
    have hnj : j ∉ T := fun e => mem_compl.mp hj (htx e)
    let Y := insert j T
    have hy : Y.card = r := by
      rw [← hx, show Y = insert j T from rfl, card_insert_of_notMem hnj]
      exact card_erase_add_one ha
    have k : size B X ≤ size B Y := by
      simpa only [← size_child] using h (⟨Y,hy⟩ : Point n r)
    have rat : size B T * (countIn B T j + 1) = size B Y * countIn B Tᶜ j := by
      rw [← count_insert B T j hnj]
      exact ratio B T j hnj
    have v : size B X * countIn B Xᶜ j ≤ size B T * (countIn B X j + 1) := calc
      _ ≤ size B Y * countIn B Tᶜ j := Nat.mul_le_mul k (count_mono B j (compl_le_compl htx))
      _ = _ := rat.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (count_mono B j htx) _)
    have w : (size B X : ℝ) * countIn B Xᶜ j ≤ size B T * ((countIn B X j : ℝ) + 1) := by
      exact_mod_cast v
    rw [eq, mul_comm s, mul_assoc] at w
    exact le_of_mul_le_mul_left w (by exact_mod_cast size_pos B X)
  have up (i) : (countIn B Xᶜ i : ℝ) ≤ s * ((countIn B X i : ℝ) + 1) := by
    by_cases hi : 0 < countIn B Xᶜ i
    · obtain ⟨j,hj⟩ := card_pos.mp hi
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      rw [← count_eq B X he, ← count_eq B Xᶜ he]
      exact upper j hj
    rw [Nat.eq_zero_of_not_pos hi, Nat.cast_zero]
    positivity
  refine ⟨s, ?_, fun i => ⟨lo i,up i⟩⟩
  obtain ⟨i,hi⟩ := majority B X (by rw [card_compl, Fintype.card_fin, hx]; omega)
  have e : (countIn B X i : ℝ) + 1 ≤ countIn B Xᶜ i := by exact_mod_cast hi
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact e.trans (up i))
    (show 0 < (countIn B X i : ℝ) + 1 by positivity)

end CameronGreedy
