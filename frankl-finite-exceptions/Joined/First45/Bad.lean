module

public import Mathlib.Tactic.FieldSimp
public import Joined.First45.Hyper
public import Joined.LastStretch.Mono

@[expose] public section

open Finset LastStretch
namespace First45
variable {V Z : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ}

theorem card_inter_sum (A Z : Finset ℕ) : ((A ∩ Z).card : ℝ) = ∑ x ∈ A, if x ∈ Z then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter]; simp

theorem avg_mean (hZ : Z ⊆ V) (ha : a ≤ V.card) : avg V a (fun A => ((A ∩ Z).card : ℝ)) = a * Z.card / V.card := by
  rcases a with _ | a
  · simp [avg_zero]
  have h := avg_mem ha (fun _ x => if x ∈ Z then (1:ℝ) else 0)
  simp only [card_inter_sum]
  rw [h]
  have : ∀ x ∈ V, avg (V.erase x) a (fun _ => if x ∈ Z then (1:ℝ) else 0) = if x ∈ Z then 1 else 0 := fun x hx =>
    avg_const (by rw [card_erase_of_mem hx]; omega) _
  rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ]
  simp; ring

theorem avg_second (hZ : Z ⊆ V) (ha : a + 1 ≤ V.card) :
    avg V (a+1) (fun A => ((A ∩ Z).card : ℝ) ^ 2) ≤
      ((a+1) * Z.card / V.card : ℝ) + ((a+1) * Z.card / V.card : ℝ) ^ 2 := by
  have hv : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have e : ∀ A : Finset ℕ, ((A ∩ Z).card : ℝ) ^ 2 = ∑ x ∈ A, if x ∈ Z then ((A ∩ Z).card : ℝ) else 0 := by
    intro A
    rw [← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, sq]
  simp only [e]
  rw [avg_mem ha (fun A x => if x ∈ Z then ((A ∩ Z).card : ℝ) else 0)]
  have h1 : ∀ x ∈ V, avg (V.erase x) a (fun A => if x ∈ Z then ((insert x A ∩ Z).card : ℝ) else 0) ≤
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
    · exact le_of_eq (by unfold avg; simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ, sum_const, nsmul_eq_mul]
  field_simp

/-- **Lemma 2.3**, with a free parameter `c` in the place of the square root -/
theorem bad_labels (hZ : Z ⊆ V) (ha : a + 1 ≤ V.card) (hf0 : ∀ A, 0 ≤ f A) (hf1 : ∀ A, f A ≤ 1) {δ κ c : ℝ} (hc : 0 < c)
    (hδ : avg V (a+1) f ≤ δ) (h : ∀ y ∈ Z, 1 - κ ≤ avg (V.erase y) a (fun A => f (insert y A))) :
    ((a+1) * Z.card / V.card : ℝ) * (1 - κ - δ - 1/(2*c)) ≤ c * δ / 2 := by
  have hv : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  set μ : ℝ := (a+1) * Z.card / V.card with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have h1 : μ * (1 - κ) ≤ avg V (a+1) (fun A => f A * (A ∩ Z).card) := by
    have e : ∀ A : Finset ℕ, f A * ((A ∩ Z).card : ℝ) = ∑ x ∈ A, if x ∈ Z then f A else 0 := by
      intro A
      rw [← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, mul_comm]
    simp only [e]
    rw [avg_mem ha (fun A x => if x ∈ Z then f A else 0)]
    have h2 : ∑ x ∈ V, (if x ∈ Z then 1 - κ else 0) ≤
        ∑ x ∈ V, avg (V.erase x) a (fun A => if x ∈ Z then f (insert x A) else 0) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact h x hx
      · exact le_of_eq (by unfold avg; simp)
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ, sum_const, nsmul_eq_mul, hμ]; ring
  have h3 : avg V (a+1) (fun A => ((A ∩ Z).card : ℝ)) = μ := by rw [avg_mean hZ ha]; push_cast; rfl
  have h4 := avg_second hZ ha
  have h5 : avg V (a+1) (fun A => f A * (A ∩ Z).card) ≤
      avg V (a+1) (fun A => μ * f A + (c/2 * f A + 1/(2*c) * (((A ∩ Z).card : ℝ)^2 - 2 * μ * (A ∩ Z).card + μ^2))) := by
    refine avg_mono fun A _ _ => ?_
    have k1 : f A ^ 2 ≤ f A := by nlinarith [hf0 A, hf1 A]
    have k2 : 0 ≤ 1/(2*c) * (c * f A - ((A ∩ Z).card - μ)) ^ 2 := by positivity
    have k3 : 1/(2*c) * (c * f A - ((A ∩ Z).card - μ)) ^ 2 =
        c/2 * f A ^ 2 - f A * ((A ∩ Z).card - μ) + 1/(2*c) * (((A ∩ Z).card : ℝ)^2 - 2 * μ * (A ∩ Z).card + μ^2) := by
      field_simp; ring
    have k4 : c/2 * f A ^ 2 ≤ c/2 * f A := by gcongr
    linarith
  rw [avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left, avg_add, avg_sub, avg_mul_left, h3, avg_const ha] at h5
  have h6 : 1/(2*c) * (avg V (a+1) (fun A => ((A ∩ Z).card : ℝ)^2) - 2*μ*μ + μ^2) ≤ 1/(2*c) * μ := by
    gcongr; linarith
  have h7 : μ * avg V (a+1) f ≤ μ * δ := by gcongr
  have h8 : c/2 * avg V (a+1) f ≤ c/2 * δ := by gcongr
  linarith

/-! ### binomial coefficients -/

/-- `C(N,g) - C(N-b,g) ≤ b C(N-1,g-1)` -/
theorem choose_drop (N g b : ℕ) (hb : b ≤ N) : (N.choose (g+1) : ℝ) ≤ (N-b).choose (g+1) + b * (N-1).choose g := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, N - b = m + 1 := ⟨N - b - 1, by omega⟩
    rw [hm, Nat.choose_succ_succ] at h1
    rw [show N - (b+1) = m by omega]
    have h2 : (m.choose g : ℝ) ≤ (N-1).choose g := by exact_mod_cast Nat.choose_le_choose g (by omega)
    push_cast at h1 ⊢; linarith

theorem choose_pred (N g : ℕ) (hN : 0 < N) : (N:ℝ) * (N-1).choose g = (g+1) * N.choose (g+1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have := Nat.add_one_mul_choose_eq m g
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h : ((m:ℝ)+1) * m.choose g = (m+1).choose (g+1) * (g+1) := by exact_mod_cast this
  push_cast; linarith

/-- avoiding `b` of `N` labels -/
theorem choose_avoid (N g b : ℕ) (hb : b ≤ N) : (1 - b * g / N : ℝ) * N.choose g ≤ (N-b).choose g := by
  rcases g with _ | g
  · simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : b = 0 := by omega
    simp
  have h1 := choose_drop N g b hb
  have h2 := choose_pred N g hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h3 : ((N-1).choose g : ℝ) = (g+1) / N * N.choose (g+1) := by field_simp; linarith
  rw [h3] at h1
  push_cast
  have : (1 - b * ((g:ℝ)+1) / N) * N.choose (g+1) = N.choose (g+1) - b * ((g+1)/N * N.choose (g+1)) := by ring
  linarith

/-- one step down, `C(N,k) (N-k) = C(N,k+1) (k+1)` -/
theorem choose_down {N k : ℕ} (h : k ≤ N) : (N.choose k : ℝ) * (N - k) = N.choose (k+1) * (k+1) := by
  have := Nat.choose_succ_right_eq N k
  have e : ((N - k : ℕ) : ℝ) = N - k := Nat.cast_sub h
  rw [← e]; exact_mod_cast this.symm

/-- `C(N,k-l) ≤ ρ^l C(N,k)` if `k ≤ ρ (N - k)` -/
theorem choose_low {N k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hk : k ≤ N) (h : (k:ℝ) ≤ ρ * (N - k)) (l : ℕ) (hl : l ≤ k) :
    (N.choose (k-l) : ℝ) ≤ ρ^l * N.choose k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, k - l = j + 1 := ⟨k - l - 1, by omega⟩
    rw [show k - (l+1) = j by omega]
    rw [hj] at h1
    have h2 := choose_down (N := N) (k := j) (by omega)
    have hjk : (j:ℝ) + 1 ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
    have hkN : (k:ℝ) ≤ N := by exact_mod_cast hk
    have h3 : (0:ℝ) < N - j := by linarith
    have h4 : (j:ℝ) + 1 ≤ ρ * (N - j) := by nlinarith
    have h5 : (0:ℝ) ≤ N.choose (j+1) := Nat.cast_nonneg _
    have h6 : (N.choose j : ℝ) ≤ ρ * N.choose (j+1) := by
      refine le_of_mul_le_mul_right ?_ h3
      rw [h2]; nlinarith
    calc _ ≤ ρ * N.choose (j+1) := h6
      _ ≤ ρ * (ρ^l * N.choose k) := by gcongr
      _ = _ := by ring

end First45
