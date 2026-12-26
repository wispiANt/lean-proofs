module

public import CrossUniform.UniformOrders

@[expose] public section

open Finset
namespace CrossUniform.Orders

def mean (m : ℕ) (f : Code m → ℚ) := (∑ o ∈ space m, f o) / (space m).card

variable {m n : ℕ} {f g : Code m → ℚ}

theorem mean_congr (h : ∀ o ∈ space m, f o = g o) : mean m f = mean m g := by
  unfold mean; rw [sum_congr rfl h]

theorem mean_le (h : ∀ o ∈ space m, f o ≤ g o) : mean m f ≤ mean m g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (space_pos m).le

theorem mean_eq (h : ∀ o ∈ space m, f o ≤ g o) (he : mean m f = mean m g) (o : Code m)
    (ho : o ∈ space m) : f o = g o := by
  by_contra hn
  exact (div_lt_div_of_pos_right (sum_lt_sum h ⟨o,ho,(h o ho).lt_of_ne hn⟩) (space_pos m)).ne he

theorem mean_mul (c : ℚ) (f : Code m → ℚ) :
    mean m (fun o => c*f o) = c*mean m f := by
  rw [mean,mean,← mul_sum, mul_div_assoc]

theorem mean_const (m : ℕ) (c : ℚ) : mean m (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (space_pos m).ne']

theorem mean_swap (F : Code m → Code n → ℚ) :
    mean m (fun i => mean n (F i)) = mean n (fun j => mean m (fun i => F i j)) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [sum_comm]
  ring

theorem mean_test {L : ℕ → Fin n} (hl : Distinct m L) (T : Finset (Fin n) → Prop)
    (a : ℕ) (ha : a ≤ m) : mean m (test m L T a) = density m L T a := by
  rw [mean,uniform_test hl T a ha,mul_comm,mul_div_cancel_right₀ _ (space_pos m).ne']

theorem slack_iff (z f : Code m → ℚ) (p : ℚ) :
    0 ≤ slack (space m) z f p ↔
      mean m (fun o => z o * f o) ≤ mean m (fun o => z o * p) := by
  simp only [slack,mul_sub,sum_sub_distrib,sub_nonneg,mean,div_le_div_iff_of_pos_right (space_pos m)]

theorem slack_zero (z f : Code m → ℚ) (p : ℚ) :
    slack (space m) z f p = 0 ↔
      mean m (fun o => z o * f o) = mean m (fun o => z o * p) := by
  simp only [slack,mul_sub,sum_sub_distrib,sub_eq_zero,mean,
    div_left_inj₀ (space_pos m).ne']
  exact eq_comm

def joint (m n : ℕ) (F : Code m → Code n → ℚ) :=
  mean m (fun i => mean n (F i))

/-- Two successive replacements with the original tilted marginals.
F is the initial test, G the test after enlarging the second prefix and
H the test after enlarging both. -/
theorem replace_twice (z F G H : Code m → Code n → ℚ)
    (first : ∀ i ∈ space m, mean n (fun j => z i j * F i j) ≤
      mean n (fun j => z i j * mean n (G i)))
    (second : ∀ j ∈ space n, ∀ v ∈ space n,
      mean m (fun i => z i j * G i v) ≤
      mean m (fun i => z i j * mean m (fun u => H u v))) :
    let left := joint m n (fun i j => z i j * F i j)
    let right := joint m n z * joint m n H
    left ≤ right ∧ (left = right →
      (∀ i ∈ space m, mean n (fun j => z i j * F i j) =
        mean n (fun j => z i j * mean n (G i))) ∧
      (∀ j ∈ space n, ∀ v ∈ space n, mean m (fun i => z i j * G i v) =
        mean m (fun i => z i j * mean m (fun u => H u v)))) := by
  intro left right
  let mid := mean n (fun j => mean n (fun v => mean m (fun i => z i j * G i v)))
  have hmid : mid = mean m (fun i => mean n (fun j => z i j * mean n (G i))) := by
    unfold mid
    have aux (j : Code n) : mean n (fun v => mean m (fun i => z i j * G i v)) =
        mean m (fun i => z i j * mean n (G i)) := by
      rw [mean_swap]
      simp only [mean_mul]
    simp only [aux]
    rw [mean_swap]
  have hend : right = mean n (fun j => mean n (fun v =>
      mean m (fun i => z i j * mean m (fun u => H u v)))) := by
    have aux (j : Code n) : mean n (fun v => mean m (fun i => z i j * mean m (fun u => H u v))) =
        joint m n H * mean m (fun i => z i j) := by
      rw [mean_swap]
      simp only [mean_mul]
      rw [← mean_swap H]
      unfold joint
      simp only [mul_comm _ (mean m (fun i => mean n (H i))),mean_mul]
    simp only [aux,mean_mul]
    rw [← mean_swap z]
    exact mul_comm _ _
  have h1 : left ≤ mid := hmid.symm ▸ mean_le first
  have h2 : mid ≤ right := by rw [hend];exact mean_le fun j hj => mean_le (second j hj)
  refine ⟨h1.trans h2,fun he => ⟨?_,?_⟩⟩
  · exact mean_eq first ((le_antisymm h1 (he ▸ h2)).trans hmid)
  · have eq : mid = right := le_antisymm h2 (he ▸ h1)
    rw [hend] at eq
    intro j hj
    exact mean_eq (second j hj) (mean_eq (fun j hj => mean_le (second j hj)) eq j hj)

end CrossUniform.Orders
