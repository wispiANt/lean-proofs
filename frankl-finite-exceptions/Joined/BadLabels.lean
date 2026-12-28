module

public import Mathlib.Tactic
public import Joined.SliceAverages

@[expose] public section

open Finset
namespace WindowRanks
variable {α : Type*} [DecidableEq α]
variable {V Z : Finset α} {a : ℕ} {f : Finset α → ℝ}

theorem card_inter_sum (A Z : Finset α) : ((A ∩ Z).card : ℝ) = ∑ x ∈ A, if x ∈ Z then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter]; simp

theorem avg_mean (hZ : Z ⊆ V) (ha : a ≤ V.card) : sliceAvg V a (fun A => ((A ∩ Z).card : ℝ)) = a * Z.card / V.card := by
  rcases a with _ | a
  · simp [avg_zero]
  have h := avg_mem ha (fun _ x => if x ∈ Z then (1:ℝ) else 0)
  simp only [card_inter_sum]
  rw [h]
  have : ∀ x ∈ V, sliceAvg (V.erase x) a (fun _ => if x ∈ Z then (1:ℝ) else 0) = if x ∈ Z then 1 else 0 := fun x hx =>
    avg_const (by rw [card_erase_of_mem hx]; omega) _
  rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ]
  simp; ring

theorem avg_second (hZ : Z ⊆ V) (ha : a + 1 ≤ V.card) :
    sliceAvg V (a+1) (fun A => ((A ∩ Z).card : ℝ) ^ 2) ≤
      ((a+1) * Z.card / V.card : ℝ) + ((a+1) * Z.card / V.card : ℝ) ^ 2 := by
  have hv : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have e : ∀ A : Finset α, ((A ∩ Z).card : ℝ) ^ 2 = ∑ x ∈ A, if x ∈ Z then ((A ∩ Z).card : ℝ) else 0 := by
    intro A
    rw [← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, sq]
  simp only [e]
  rw [avg_mem ha (fun A x => if x ∈ Z then ((A ∩ Z).card : ℝ) else 0)]
  have h1 : ∀ x ∈ V, sliceAvg (V.erase x) a (fun A => if x ∈ Z then ((insert x A ∩ Z).card : ℝ) else 0) ≤
      if x ∈ Z then (1 + (a+1) * Z.card / V.card : ℝ) else 0 := by
    intro x hx
    have hc : (V.erase x).card + 1 = V.card := card_erase_add_one hx
    split_ifs with hxZ
    · have h2 : ∀ A ⊆ V.erase x, A.card = a → ((insert x A ∩ Z).card : ℝ) = 1 + ((A ∩ Z.erase x).card : ℝ) := by
        intro A hA _
        have hxA : x ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
        have : insert x A ∩ Z = insert x (A ∩ Z.erase x) := by
          ext y; simp only [mem_inter, mem_insert, mem_erase]
          by_cases hy : y = x <;> simp [hy, hxZ]
        rw [this, card_insert_of_notMem fun h => hxA (mem_inter.mp h).1]; push_cast; ring
      rw [avg_congr h2, avg_add, avg_const (by omega), avg_mean (erase_subset_erase _ hZ) (by omega)]
      have hz : ((Z.erase x).card : ℝ) + 1 = Z.card := by exact_mod_cast card_erase_add_one hxZ
      have hc' : ((V.erase x).card : ℝ) + 1 = V.card := by exact_mod_cast hc
      have hac : (a:ℝ) ≤ (V.erase x).card := by exact_mod_cast (by omega : a ≤ (V.erase x).card)
      rcases Nat.eq_zero_or_pos (V.erase x).card with h0 | h0
      · rw [h0]; simp only [CharP.cast_eq_zero, div_zero, add_zero, le_add_iff_nonneg_right]; positivity
      have h0' : (0:ℝ) < (V.erase x).card := by exact_mod_cast h0
      have : (a * (Z.erase x).card / (V.erase x).card : ℝ) ≤ (a+1) * Z.card / V.card := by
        rw [← hz, ← hc', div_le_div_iff₀ h0' (by linarith)]
        have : (0:ℝ) ≤ (Z.erase x).card := Nat.cast_nonneg _
        nlinarith [mul_nonneg this (sub_nonneg.mpr hac), mul_nonneg (Nat.cast_nonneg (α := ℝ) a) h0'.le]
      linarith
    · exact le_of_eq (by unfold sliceAvg; simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ, sum_const, nsmul_eq_mul]
  field_simp

/-- **Lemma 2.3**, with a free parameter `c` in the place of the square root -/
theorem bad_labels (hZ : Z ⊆ V) (ha : a + 1 ≤ V.card) (hf0 : ∀ A, 0 ≤ f A) (hf1 : ∀ A, f A ≤ 1) {δ κ c : ℝ} (hc : 0 < c)
    (hδ : sliceAvg V (a+1) f ≤ δ) (h : ∀ y ∈ Z, 1 - κ ≤ sliceAvg (V.erase y) a (fun A => f (insert y A))) :
    ((a+1) * Z.card / V.card : ℝ) * (1 - κ - δ - 1/(2*c)) ≤ c * δ / 2 := by
  have hv : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  set μ : ℝ := (a+1) * Z.card / V.card with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have h1 : μ * (1 - κ) ≤ sliceAvg V (a+1) (fun A => f A * (A ∩ Z).card) := by
    have e : ∀ A : Finset α, f A * ((A ∩ Z).card : ℝ) = ∑ x ∈ A, if x ∈ Z then f A else 0 := by
      intro A
      rw [← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, mul_comm]
    simp only [e]
    rw [avg_mem ha (fun A x => if x ∈ Z then f A else 0)]
    have h2 : ∑ x ∈ V, (if x ∈ Z then 1 - κ else 0) ≤
        ∑ x ∈ V, sliceAvg (V.erase x) a (fun A => if x ∈ Z then f (insert x A) else 0) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact h x hx
      · exact le_of_eq (by unfold sliceAvg; simp)
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ, sum_const, nsmul_eq_mul, hμ]; ring
  have h3 : sliceAvg V (a+1) (fun A => ((A ∩ Z).card : ℝ)) = μ := by rw [avg_mean hZ ha]; push_cast; rfl
  have h4 := avg_second hZ ha
  have h5 : sliceAvg V (a+1) (fun A => f A * (A ∩ Z).card) ≤
      sliceAvg V (a+1) (fun A => μ * f A + (c/2 * f A + 1/(2*c) * (((A ∩ Z).card : ℝ)^2 - 2 * μ * (A ∩ Z).card + μ^2))) := by
    refine avg_mono fun A _ _ => ?_
    have k1 : f A ^ 2 ≤ f A := by nlinarith [hf0 A, hf1 A]
    have k2 : 0 ≤ 1/(2*c) * (c * f A - ((A ∩ Z).card - μ)) ^ 2 := by positivity
    have k3 : 1/(2*c) * (c * f A - ((A ∩ Z).card - μ)) ^ 2 =
        c/2 * f A ^ 2 - f A * ((A ∩ Z).card - μ) + 1/(2*c) * (((A ∩ Z).card : ℝ)^2 - 2 * μ * (A ∩ Z).card + μ^2) := by
      field_simp; ring
    have k4 : c/2 * f A ^ 2 ≤ c/2 * f A := by gcongr
    linarith
  rw [avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left, avg_add, avg_sub, avg_mul_left, h3, avg_const ha] at h5
  have h6 : 1/(2*c) * (sliceAvg V (a+1) (fun A => ((A ∩ Z).card : ℝ)^2) - 2*μ*μ + μ^2) ≤ 1/(2*c) * μ := by
    gcongr; linarith
  have h7 : μ * sliceAvg V (a+1) f ≤ μ * δ := by gcongr
  have h8 : c/2 * sliceAvg V (a+1) f ≤ c/2 * δ := by gcongr
  linarith

end WindowRanks
