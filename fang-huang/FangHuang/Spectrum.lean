module
public import FangHuang.Core

@[expose] public section
namespace FangHuang
open Finset
variable {n : ℕ}

def toggle (i : Fin n) (x : Vertex n) : Vertex n :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem toggle_twice (i : Fin n) (x : Vertex n) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem chi_toggle {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (x : Vertex n) :
    chi s (toggle i x) = chi s x := by
  apply prod_congr rfl
  intro j hj
  simp [toggle, show j ≠ i from fun h => hi (h ▸ hj)]

abbrev wt (x : Vertex n) := hammingDist x (fun _ => false)

theorem wt_toggle {i : Fin n} {x : Vertex n} (h : x i = false) :
    wt (toggle i x) = wt x + 1 := by
  have he : univ.filter (fun j => toggle i x j ≠ false) =
      insert i (univ.filter (fun j => x j ≠ false)) := by
    ext j
    by_cases hj : j = i <;> simp [toggle, hj, h]
  unfold wt hammingDist
  rw [he, card_insert_of_notMem (by simp [h])]

theorem wt_bound (x : Vertex n) : wt x ≤ n := by
  simpa [wt,hammingDist] using (card_filter_le (univ : Finset (Fin n)) (fun j => x j ≠ false))

noncomputable def slice (A : Finset (Vertex n)) (f : ℕ → ℝ) (s : Finset (Fin n)) :=
  ∑ x ∈ A, f (wt x) * chi s x

theorem difference (A : Finset (Vertex n)) (f : ℕ → ℝ) (i : Fin n)
    (stable : ∀ x ∈ A, toggle i x ∈ A) (s : Finset (Fin n)) (hi : i ∉ s) :
    slice A f (insert i s) =
    slice (A.filter fun x => x i = false) (fun d => f d - f (d+1)) s := by
  let g := fun x : Vertex n => f (wt x) * chi (insert i s) x
  have e : (∑ x ∈ A with ¬ x i = false, g x) =
      ∑ x ∈ A with x i = false, g (toggle i x) := by
    symm
    apply sum_bij' (fun x _ => toggle i x) (fun x _ => toggle i x)
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x hx, by simp [toggle,h]⟩
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x hx, by simp [toggle,h]⟩
    · intros; simp
    · intros; simp
    · intros; rfl
  change ∑ x ∈ A, g x = _
  rw [← sum_filter_add_sum_filter_not A (fun x => x i = false) g, e, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have h := (mem_filter.mp hx).2
  dsimp [g]
  rw [wt_toggle h]
  have he (y : Vertex n) : chi (insert i s) y =
      (if y i then (-1 : ℝ) else 1) * chi s y := prod_insert hi
  rw [he, he, chi_toggle hi]
  simp [toggle, h, add_mul, sub_eq_add_neg]

theorem eig_eq (a : ℕ → ℝ) {s t : Finset (Fin n)} (h : s.card = t.card) :
    eig a s = eig a t := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  let p := e.extendSubtype
  have hp : s.image p = t := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact e.extendSubtype_mem i hi
    · rw [card_image_of_injective _ p.injective, h]
  let E : Vertex n ≃ Vertex n :=
    ⟨fun x => x ∘ p, fun x => x ∘ p.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  unfold eig
  rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro x _
  have hw : wt (E x) = wt x := by
    unfold wt hammingDist
    rw [card_filter, card_filter]
    exact Equiv.sum_comp p (fun i => if x i ≠ false then 1 else 0)
  change -a (wt (E x)) * chi s (E x) = _
  rw [hw, ← hp]
  unfold chi
  rw [prod_image p.injective.injOn]
  rfl

theorem slice_le (A : Finset (Vertex n)) (f : ℕ → ℝ) (s : Finset (Fin n))
    (h : ∀ x ∈ A, 0 ≤ f (wt x)) : slice A f s ≤ slice A f ∅ := by
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (h x hx)
  have hs : chi s x ^ 2 = 1 := by
    rw [chi, ← prod_pow]
    apply prod_eq_one
    intro i _
    cases x i <;> norm_num
  rw [show chi ∅ x = 1 by simp [chi]]
  nlinarith [sq_nonneg (chi s x - 1)]

theorem eig_one (a : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (s t : Finset (Fin n)) (hs : 1 ≤ s.card) (ht : t.card = 1) :
    eig a s ≤ eig a t := by
  obtain ⟨i,hi⟩ := card_pos.mp hs
  rw [eig_eq a (s := t) (t := {i}) (by simp [ht])]
  change slice univ (fun d => -a d) s ≤ slice univ (fun d => -a d) (insert i ∅)
  conv_lhs => rw [← insert_erase hi]
  rw [difference _ _ i (by simp) _ (notMem_erase _ _),
      difference _ _ i (by simp) _ (notMem_empty _)]
  apply slice_le
  intro x hx
  have hb := wt_bound (toggle i x)
  rw [wt_toggle (mem_filter.mp hx).2] at hb
  exact sub_nonneg.mpr (neg_le_neg (hm _ _ (Nat.le_succ _) hb))

theorem eig_two (a : ℕ → ℝ) (hc : ∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1))
    (s t : Finset (Fin n)) (hs : 2 ≤ s.card) (ht : t.card = 2) :
    eig a s ≤ eig a t := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by rw [card_erase_of_mem hi]; omega)
  have hji := (mem_erase.mp hj).1
  have hij := Ne.symm hji
  rw [eig_eq a (s := t) (t := {i,j}) (by simp [ht,hij])]
  change slice univ (fun d => -a d) s ≤ slice univ (fun d => -a d) (insert i (insert j ∅))
  conv_lhs => rw [← insert_erase hi]
  rw [difference _ _ i (by simp) _ (notMem_erase _ _),
      difference _ _ i (by simp) _ (by simp [hij])]
  have stable : ∀ x ∈ (univ : Finset (Vertex n)).filter (fun x => x i = false),
      toggle j x ∈ univ.filter (fun x => x i = false) := by
    simp [toggle,hij]
  conv_lhs => rw [← insert_erase hj]
  rw [difference _ _ j stable _ (notMem_erase _ _), difference _ _ j stable _ (notMem_empty _)]
  apply slice_le
  intro x hx
  obtain ⟨hx,hxj⟩ := mem_filter.mp hx
  have hxi := (mem_filter.mp hx).2
  have hb := wt_bound (toggle i (toggle j x))
  rw [wt_toggle (show toggle j x i = false by simp [toggle,hij,hxi]), wt_toggle hxj] at hb
  linarith [hc (wt x) hb]

end FangHuang
