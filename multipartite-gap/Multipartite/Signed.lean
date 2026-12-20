module
public import Multipartite.Words
@[expose] public section
namespace Gap
open Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {k d : ℕ}

private theorem orthogonal (σ : Fin k → α → ℝ)
    (h : ∀ i j, i ≠ j → (univ.filter fun x => σ i x * σ j x ≠ 0).card ≤ d)
    (opp : ∀ i j, i ≠ j → ∃ x, σ i x * σ j x = -1)
    (B : ℝ) (diag : ∀ i, ∑ S ∈ univ.powerset.filter (fun S : Finset α => S.card ≤ d),
      (∏ x ∈ S, σ i x) * (∏ x ∈ S, σ i x) ≤ B) (hk : 0 < k) : (k : ℝ) ≤ B := by
  let P := univ.powerset.filter (fun S : Finset α => S.card ≤ d)
  let f := fun i (S : Finset α) => ∏ x ∈ S, σ i x
  have zero : ∀ i j, i ≠ j → ∑ S ∈ P, f i S * f j S = 0 := by
    intro i j hij
    simp only [f, ← prod_mul_distrib]
    rw [sum_subset (filter_subset _ _) (s₂ := (univ : Finset α).powerset), ← prod_one_add]
    · obtain ⟨x,hx⟩ := opp i j hij
      exact prod_eq_zero (mem_univ x) (by rw [hx]; ring)
    · intro S hS hn
      by_cases he : ∃ x ∈ S, σ i x * σ j x = 0
      · obtain ⟨x,hx,he⟩ := he
        exact prod_eq_zero hx he
      · apply False.elim; apply hn; apply mem_filter.mpr; refine ⟨hS, le_trans (card_le_card ?_) (h i j hij)⟩
        intro x hx; exact mem_filter.mpr ⟨mem_univ _, fun e => he ⟨x,hx,e⟩⟩
  have aux : (k : ℝ)*k ≤ k*B := by
    calc
      _ = (∑ i, f i ∅) * (∑ i, f i ∅) := by simp [f]
      _ ≤ ∑ S ∈ P, (∑ i, f i S) * (∑ i, f i S) :=
        single_le_sum (f := fun S => (∑ i, f i S) * (∑ i, f i S))
          (fun _ _ => mul_self_nonneg _) (by simp [P])
      _ = ∑ i, ∑ j, ∑ S ∈ P, f i S * f j S := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ _ : Fin k, B := by
        apply sum_le_sum
        intro i _
        rw [sum_eq_single i (fun j _ hj => zero i j hj.symm) (by simp)]
        exact diag i
      _ = _ := by simp
  exact le_of_mul_le_mul_left aux (by positivity)

theorem signed (A B : Fin k → Finset α) (hk : 0 < k)
    (dis : ∀ i, Disjoint (A i) (B i))
    (cross : ∀ i j, i ≠ j → (A i ∩ B j).Nonempty)
    (small : ∀ i j, i ≠ j → ((A i ∪ B i) ∩ (A j ∪ B j)).card ≤ d)
    {n : ℕ} (size : ∀ i, (A i ∪ B i).card ≤ n)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (k : ℝ) ≤ (1+z)^n / z^d := by
  let σ := fun i x => if x ∈ A i then (1 : ℝ) else if x ∈ B i then -1 else 0
  refine orthogonal (d := d) σ ?_ ?_ _ ?_ hk
  · intro i j hij
    apply le_trans _ (small i j hij)
    apply card_le_card
    intro x hx
    simp [σ] at hx ⊢
    grind
  · intro i j hij
    obtain ⟨x,hx⟩ := cross i j hij
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have c := disjoint_left.mp (dis j).symm b
    exact ⟨x, by simp [σ,a,b,c]⟩
  · intro i
    rw [le_div_iff₀ (by positivity), sum_mul]
    let g := fun x => if x ∈ A i ∪ B i then z else 0
    calc
      _ ≤ ∑ S ∈ (univ : Finset α).powerset, ∏ x ∈ S, g x := by
        rw [← sum_filter_add_sum_filter_not (univ : Finset α).powerset (fun S : Finset α => S.card ≤ d)]
        refine le_add_of_le_of_nonneg (sum_le_sum ?_) ?_
        case refine_2 => exact sum_nonneg (fun _ _ =>
          prod_nonneg fun x _ => by unfold g; split <;> positivity)
        intro S hS
        have eq : ∀ x, g x = σ i x * σ i x * z := by
          intro x
          unfold g σ
          simp only [mem_union]
          split_ifs <;> first | ring1 | grind
        simp only [eq, prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hz' (mem_filter.mp hS).2)
          (mul_self_nonneg _)
      _ = (1+z)^(A i ∪ B i).card := by
        rw [← prod_one_add, ← prod_const]
        symm
        trans ∏ x ∈ A i ∪ B i, (1 + g x)
        · exact prod_congr rfl fun x hx => by simp only [g,hx,ite_true]
        · exact prod_subset (subset_univ _) fun x _ hx => by simp only [g,hx,ite_false,add_zero]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (size i)
end Gap
