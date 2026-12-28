module

public import FixedProof.Scores.DriftB
public import FixedProof.Scores.SizeD
public import FixedProof.Last.Cutoff

@[expose] public section

/-! Lemma 43 (b), first claim: `M(g) = E T g(Y₀) + O(S²/m)`, for every smooth `g`. `M(g) = Σ_j E (f_j - s_j) g(Y_j)`, (14.1). -/
open Finset
open scoped Pointwise

namespace Last.Sc

/-! ## The sum over the clip -/

theorem weight_aux {x : ℝ} (hx : 0 ≤ x) : x * (1 + x) ^ 2 ≤ 4 * (1 + x ^ 3) := by nlinarith [mul_nonneg hx (sq_nonneg (x - 1)), sq_nonneg (x - 1)]

/-- one rank: `|j| √p ≤ (|j| p (1 + |j|³/S³) + 4 S³/(S + |j|)²)/2` -/
theorem rank_amgm {S y p : ℝ} (hS : 1 ≤ S) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    y * √p ≤ (y + y ^ 4 / S ^ 3) * p + 4 * S ^ 3 * (1 / (S + y) ^ 2) := by
  have S0 : 0 < S := by linarith
  set w := 1 + (y / S) ^ 3 with hw
  have w0 : 0 < w := by positivity
  have h1 : √p ≤ w * p + 1 / w := by
    have h2 := Real.sq_sqrt hp
    have h3 : 0 ≤ (√p * w - 1) ^ 2 + √p * w := by positivity
    have h4 : √p * w ≤ (w * p + 1 / w) * w := by
      have : (w * p + 1 / w) * w = w ^ 2 * √p ^ 2 + 1 := by rw [h2]; field_simp
      rw [this]; nlinarith [sq_nonneg (√p * w - 1), Real.sqrt_nonneg p]
    exact le_of_mul_le_mul_right h4 w0
  have h5 : y * (1 / w) ≤ 4 * S ^ 3 * (1 / (S + y) ^ 2) := by
    have h6 := weight_aux (x := y / S) (by positivity)
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ w0 (by positivity)]
    calc y * (S + y) ^ 2 = S ^ 3 * (y / S * (1 + y / S) ^ 2) := by field_simp
      _ ≤ S ^ 3 * (4 * w) := by gcongr
      _ = _ := by ring
  calc y * √p ≤ y * (w * p + 1 / w) := by gcongr
    _ = (y + y ^ 4 / S ^ 3) * p + y * (1 / w) := by rw [hw]; field_simp
    _ ≤ _ := by gcongr

theorem sum_clip_sq {S : ℝ} (hS : 1 ≤ S) (A : ℕ) (L : ℕ) (hL : L ≤ A) : ∑ j ∈ Ioc (-(A : ℤ)) L, 1 / (S + |(j : ℝ)|) ^ 2 ≤ 4 / S := by
  have S0 : 0 < S := by linarith
  have h1 : Ioc (-(A : ℤ)) L ⊆ (range (A + 1)).image (fun y : ℕ => (y : ℤ)) ∪ (range (A + 1)).image (fun y : ℕ => -(y : ℤ)) := fun j hj => by
    rw [mem_Ioc] at hj
    simp only [mem_union, mem_image, mem_range]
    rcases le_total 0 j with h | h
    · exact Or.inl ⟨j.toNat, by omega, by omega⟩
    · exact Or.inr ⟨(-j).toNat, by omega, by omega⟩
  have h2 := sum_inv_sq hS (A + 1)
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans ?_
  refine (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans (sum_union_inter (f := fun j : ℤ => 1 / (S + |(j : ℝ)|) ^ 2)).le |>.trans ?_
  rw [sum_image fun x _ y _ h => by simpa using h, sum_image fun x _ y _ h => by simpa using h]
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
  linarith [show 4 / S = 2 / S + 2 / S by ring]

/-- `a_j = 1_{T ≥ j} - s_j` -/
noncomputable def aj (T j : ℤ) : ℝ := (if j ≤ T then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0

theorem aj_abs (T j : ℤ) : |aj T j| ≤ 1 := by unfold aj; split_ifs <;> norm_num

variable {n m : ℕ}

theorem aj_sum {A L : ℕ} (hL : L ≤ A) {T : ℤ} (h1 : -(A : ℤ) ≤ T) (h2 : T ≤ L) : ∑ j ∈ Ioc (-(A : ℤ)) L, aj T j = T := by
  have := telescope (fun j => (j : ℝ)) h1 h2 (by omega) (by omega : (0 : ℤ) ≤ L)
  simp only [Int.cast_zero, sub_zero] at this
  rw [this]; refine sum_congr rfl fun j _ => ?_
  unfold aj; push_cast; ring

theorem aj_pow {A L : ℕ} {T : ℤ} (k : ℕ) : ∑ j ∈ Ioc (-(A : ℤ)) L, |(j : ℝ)| ^ k * |aj T j| ≤ |(T : ℝ)| ^ (k + 1) := by
  set I : Finset ℤ := Ioc (min 0 T) (max 0 T)
  have cI : (I.card : ℝ) = |(T : ℝ)| := by
    rw [Int.card_Ioc]
    rcases le_total 0 T with h | h
    · rw [min_eq_left h, max_eq_right h, sub_zero, abs_of_nonneg (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg h
    · rw [min_eq_right h, max_eq_left h, zero_sub, abs_of_nonpos (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h)
  calc _ ≤ ∑ j ∈ Ioc (-(A : ℤ)) L, if j ∈ I then |(T : ℝ)| ^ k else 0 := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j ∈ I
        · rw [ite_eq_left hj]
          have b2 : |j| ≤ |T| := by simp only [I, mem_Ioc] at hj; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
          have b3 : |(j : ℝ)| ≤ |(T : ℝ)| := by exact_mod_cast b2
          calc _ ≤ |(T : ℝ)| ^ k * 1 := by gcongr; exact aj_abs _ _
            _ = _ := mul_one _
        · rw [ite_eq_right hj]
          have : (j ≤ T) ↔ (j ≤ 0) := by simp only [I, mem_Ioc] at hj; omega
          simp [aj, this]
    _ ≤ ∑ j ∈ I, |(T : ℝ)| ^ k := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2) fun _ _ _ => by positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul, cI]; ring

/-- `Σ_j |j| √(E|a_j|) ≤ C S²` -/
theorem tail_sum {S C₀ : ℝ} (hS : 1 ≤ S) {A L : ℕ} (hL : L ≤ A) {T : Equiv.Perm (Fin n) → ℤ}
    (h2 : avg n m (fun σ => |(T σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2) (h5 : avg n m (fun σ => |(T σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5) :
    ∑ j ∈ Ioc (-(A : ℤ)) L, |(j : ℝ)| * √(avg n m fun σ => |aj (T σ) j|) ≤ (2 * C₀ + 16) * S ^ 2 := by
  have S0 : 0 < S := by linarith
  have s1 : ∑ j ∈ Ioc (-(A : ℤ)) L, (|(j : ℝ)| + |(j : ℝ)| ^ 4 / S ^ 3) * avg n m (fun σ => |aj (T σ) j|) ≤ 2 * C₀ * S ^ 2 := by
    calc _ = avg n m (fun σ => ∑ j ∈ Ioc (-(A : ℤ)) L, |(j : ℝ)| ^ 1 * |aj (T σ) j|) +
          1 / S ^ 3 * avg n m (fun σ => ∑ j ∈ Ioc (-(A : ℤ)) L, |(j : ℝ)| ^ 4 * |aj (T σ) j|) := by
            rw [avg_sum, avg_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            rw [avg_mul, avg_mul]; ring
      _ ≤ C₀ * S ^ 2 + 1 / S ^ 3 * (C₀ * S ^ 5) := by
            gcongr
            · exact (avg_mono fun σ _ => aj_pow 1).trans h2
            · exact (avg_mono fun σ _ => aj_pow 4).trans h5
      _ = _ := by field_simp; ring
  calc _ ≤ ∑ j ∈ Ioc (-(A : ℤ)) L, ((|(j : ℝ)| + |(j : ℝ)| ^ 4 / S ^ 3) * avg n m (fun σ => |aj (T σ) j|) + 4 * S ^ 3 * (1 / (S + |(j : ℝ)|) ^ 2)) :=
        sum_le_sum fun j _ => rank_amgm hS (abs_nonneg _) (avg_nonneg fun _ _ => abs_nonneg _)
    _ = _ + 4 * S ^ 3 * ∑ j ∈ Ioc (-(A : ℤ)) L, 1 / (S + |(j : ℝ)|) ^ 2 := by rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * C₀ * S ^ 2 + 4 * S ^ 3 * (4 / S) := by gcongr; exact sum_clip_sq hS A L hL
    _ = _ := by field_simp; ring

end Last.Sc
