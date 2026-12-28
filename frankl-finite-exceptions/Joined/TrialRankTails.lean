module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace Window.Pairs

private theorem reciprocal_square_sum (S : ℝ) (hS : 1 ≤ S) (N : ℕ) :
    (∑ n ∈ Finset.range N, (S / (S + n)) ^ 2) ≤ 2 * S := by
  have hS' : 0 < S := by linarith
  have step (n : ℕ) :
      (S / (S + n)) ^ 2 ≤
        2 * S ^ 2 * ((S + n)⁻¹ - (S + (n + 1 : ℕ))⁻¹) := by
    push_cast
    have hn : 1 ≤ S + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < S + (n : ℝ) := by linarith
    have hp' : 0 < S + (n : ℝ) + 1 := by linarith
    have he : (S + (n : ℝ) + 1) ≤ 2 * (S + n) := by linarith
    rw [div_pow, show S + ((n : ℝ) + 1) = S + n + 1 by ring,
      show (S + (n : ℝ))⁻¹ - (S + n + 1)⁻¹ =
        1 / ((S + n) * (S + n + 1)) by field_simp; ring]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      S ^ 2 * ((S + n) * (S + n + 1))
        ≤ S ^ 2 * ((S + n) * (2 * (S + n))) := by gcongr
      _ = 2 * S ^ 2 * (S + n) ^ 2 := by ring
  have telescope (m : ℕ) :
      (∑ n ∈ Finset.range m, ((S + n)⁻¹ - (S + (n + 1 : ℕ))⁻¹)) =
        S⁻¹ - (S + m)⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  calc
    _ ≤ ∑ n ∈ Finset.range N, 2 * S ^ 2 *
        ((S + n)⁻¹ - (S + (n + 1 : ℕ))⁻¹) := Finset.sum_le_sum fun n _ => step n
    _ = 2 * S ^ 2 * (S⁻¹ - (S + N)⁻¹) := by rw [← Finset.mul_sum, telescope]
    _ ≤ 2 * S ^ 2 * S⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = 2 * S := by field_simp

private theorem signed_reciprocal_square_sum (s : Finset ℤ) (S : ℝ) (hS : 1 ≤ S) :
    (∑ i ∈ s, (S / (S + i.natAbs)) ^ 2) ≤ 4 * S := by
  let f (n : ℕ) := (S / (S + n)) ^ 2
  let N := (s.image Int.natAbs).sup id + 1
  have inside (t : Finset ℤ) (ht : t ⊆ s) :
      t.image Int.natAbs ⊆ Finset.range N := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (ht hi))))
  have part (t : Finset ℤ) (ht : t ⊆ s)
      (hinj : ∀ i ∈ t, ∀ j ∈ t, i.natAbs = j.natAbs → i = j) :
      (∑ i ∈ t, f i.natAbs) ≤ 2 * S := by
    rw [← Finset.sum_image (fun i hi j hj hij => hinj i hi j hj hij)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (inside t ht)
      (fun n _ _ => sq_nonneg (S / (S + n)))).trans (reciprocal_square_sum S hS N)
  change (∑ i ∈ s, f i.natAbs) ≤ 4 * S
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i : ℤ => 0 ≤ i)]
  have hp := part (s.filter fun i => 0 ≤ i) (Finset.filter_subset _ _) (by
    intro i hi j hj hij
    have hii := Int.eq_natAbs_of_nonneg (Finset.mem_filter.mp hi).2
    have hjj := Int.eq_natAbs_of_nonneg (Finset.mem_filter.mp hj).2
    omega)
  have hm := part (s.filter fun i => ¬ 0 ≤ i) (Finset.filter_subset _ _) (by
    intro i hi j hj hij
    have hi' : i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hj' : j < 0 := lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hii := Int.ofNat_natAbs_of_nonpos hi'.le
    have hjj := Int.ofNat_natAbs_of_nonpos hj'.le
    omega)
  linarith

/-- Summable quarter-power tail envelope from the sixteenth-moment estimate in §32.6.
The hypotheses encode that the tail lies in [0,1] and that its sixteenth-moment
Markov bound has constant A⁴. The conclusion is uniform over the clipped support. -/
theorem trial_rank_tail_sum (s : Finset ℤ) (S A : ℝ) (q : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ s, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (j : ℕ) (hj : j ≤ 2) :
    (∑ i ∈ s, (1 + i.natAbs / S) ^ j * q i) ≤ 64 * A * S := by
  have hS' : 0 < S := by linarith
  have pointwise (i : ℤ) (hi : i ∈ s) :
      (1 + i.natAbs / S) ^ j * q i ≤ 16 * A * (S / (S + i.natAbs)) ^ 2 := by
    let n : ℝ := i.natAbs
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hSn : 0 < S + n := by linarith
    have hroot : q i * n ^ 4 ≤ A * S ^ 4 := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      convert hM i hi using 1 <;> ring
    have hpoly : q i * (S + n) ^ 4 ≤ 16 * A * S ^ 4 := by
      by_cases h : n ≤ S
      · calc
          _ ≤ A * (2 * S) ^ 4 := by
            gcongr
            · exact (hq i hi).2.trans hA
            · linarith
          _ = _ := by ring
      · calc
          _ ≤ q i * (2 * n) ^ 4 := by
            gcongr
            · exact (hq i hi).1
            · linarith [lt_of_not_ge h]
          _ = 16 * (q i * n ^ 4) := by ring
          _ ≤ _ := by linarith
    change (1 + n / S) ^ j * q i ≤ 16 * A * (S / (S + n)) ^ 2
    calc
      _ ≤ (1 + n / S) ^ 2 * q i := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith [div_nonneg hn hS'.le]) hj) (hq i hi).1
      _ = (S + n) ^ 2 * q i / S ^ 2 := by field_simp
      _ ≤ 16 * A * (S / (S + n)) ^ 2 := by
        rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hpoly]
  calc
    _ ≤ ∑ i ∈ s, 16 * A * (S / (S + i.natAbs)) ^ 2 :=
      Finset.sum_le_sum pointwise
    _ = 16 * A * (∑ i ∈ s, (S / (S + i.natAbs)) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have hs := signed_reciprocal_square_sum s S hS
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * A by linarith)]

/-- The rank deviation of a clipped cutoff obeys the sixteenth-moment Markov
bound. The formula also works under a nonnegative finite design law. -/
theorem trial_rank_markov {Ω : Type*} (outcomes : Finset Ω)
    (mass : Ω → ℝ) (cutoff : Ω → ℤ)
    (hmass : ∀ ω ∈ outcomes, 0 ≤ mass ω) (i : ℤ) :
    (∑ ω ∈ outcomes, if (i ≤ cutoff ω ↔ i ≤ 0) then 0 else mass ω) *
        (i.natAbs : ℝ) ^ 16 ≤
      ∑ ω ∈ outcomes, mass ω * (cutoff ω).natAbs ^ 16 := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω hω
  split
  · simp only [zero_mul]
    exact mul_nonneg (hmass ω hω) (by positivity)
  · rename_i h
    have habs : i.natAbs ≤ (cutoff ω).natAbs := by omega
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast habs) 16) (hmass ω hω)

/-- The average normalization error in §32.6(2) is summable at the stated
scale once it has the pointwise conditional bound and the rank tail. -/
theorem trial_normalization_rank_budget (s : Finset ℤ) (S A K P ε : ℝ) (q : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K) (hP : 0 < P) (hε : 0 ≤ ε)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ s, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16) :
    (∑ i ∈ s, q i * (S / K + (ε + (1 + i.natAbs) / K) * S / P)) ≤
      64 * A * (S ^ 2 / K + ε * S ^ 2 / P + S ^ 3 / (K * P)) := by
  have hS' : 0 < S := by linarith
  have h0 : (∑ i ∈ s, q i) ≤ 64 * A * S := by
    simpa using trial_rank_tail_sum s S A q hS hA hq hM 0 (by decide)
  have h1 : (∑ i ∈ s, (1 + i.natAbs / S) * q i) ≤ 64 * A * S := by
    simpa using trial_rank_tail_sum s S A q hS hA hq hM 1 (by decide)
  calc
    _ ≤ (∑ i ∈ s, ((S / K + ε * S / P) * q i +
        S ^ 2 / (K * P) * ((1 + i.natAbs / S) * q i))) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := mul_le_mul_of_nonneg_right hS
            (show 0 ≤ S / (K * P) * q i by
              exact mul_nonneg (by positivity) (hq i hi).1)
          have he :
              (S / K + ε * S / P) * q i +
                S ^ 2 / (K * P) * ((1 + i.natAbs / S) * q i) -
                q i * (S / K + (ε + (1 + i.natAbs) / K) * S / P) =
              S * (S / (K * P) * q i) - 1 * (S / (K * P) * q i) := by
                field_simp
                ring
          linarith only [h, he]
    _ = (S / K + ε * S / P) * (∑ i ∈ s, q i) +
        S ^ 2 / (K * P) * (∑ i ∈ s, (1 + i.natAbs / S) * q i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (S / K + ε * S / P) * (64 * A * S) +
        S ^ 2 / (K * P) * (64 * A * S) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring

/-- The path lengths in §32.6(4) cost one factor of S on each axis. The
double-term estimate includes the additional inverse grid scale coming
from the consecutive difference of the trial weights. -/
theorem trial_private_rank_budget (s t : Finset ℤ) (S A K P : ℝ) (q u : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K) (hP : 0 < P)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hu : ∀ i ∈ t, 0 ≤ u i ∧ u i ≤ 1)
    (hqM : ∀ i ∈ s, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (huM : ∀ i ∈ t, u i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16) :
    (∑ i ∈ s, (i.natAbs : ℝ) * q i / K) ≤ 64 * A * S ^ 2 / K ∧
    (∑ j ∈ t, (j.natAbs : ℝ) * u j / K) ≤ 64 * A * S ^ 2 / K ∧
    (∑ i ∈ s, ∑ j ∈ t, ((i.natAbs : ℝ) + j.natAbs) * q i * u j / (K * P)) ≤
      2 * (64 * A) ^ 2 * S ^ 3 / (K * P) := by
  have hS' : 0 < S := by linarith
  have budgets (w : Finset ℤ) (v : ℤ → ℝ)
      (hv : ∀ i ∈ w, 0 ≤ v i ∧ v i ≤ 1)
      (hm : ∀ i ∈ w, v i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16) :
      (∑ i ∈ w, v i) ≤ 64 * A * S ∧
        (∑ i ∈ w, (i.natAbs : ℝ) * v i) ≤ 64 * A * S ^ 2 := by
    refine ⟨by simpa using trial_rank_tail_sum w S A v hS hA hv hm 0 (by decide), ?_⟩
    have h1 := trial_rank_tail_sum w S A v hS hA hv hm 1 (by decide)
    calc
      _ ≤ ∑ i ∈ w, S * ((1 + i.natAbs / S) ^ 1 * v i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_one, ← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hS'.ne']
        exact mul_le_mul_of_nonneg_right (by linarith) (hv i hi).1
      _ = S * (∑ i ∈ w, (1 + i.natAbs / S) ^ 1 * v i) := by rw [Finset.mul_sum]
      _ ≤ S * (64 * A * S) := mul_le_mul_of_nonneg_left h1 hS'.le
      _ = _ := by ring
  obtain ⟨ha, hma⟩ := budgets s q hq hqM
  obtain ⟨hb, hmb⟩ := budgets t u hu huM
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hma hK.le
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hmb hK.le
  · simp_rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hK.le hP.le)
    calc
      _ = (∑ i ∈ s, (i.natAbs : ℝ) * q i) * (∑ j ∈ t, u j) +
          (∑ i ∈ s, q i) * (∑ j ∈ t, (j.natAbs : ℝ) * u j) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ (64 * A * S ^ 2) * (64 * A * S) + (64 * A * S) * (64 * A * S ^ 2) := by
        exact add_le_add (mul_le_mul hma hb (by exact Finset.sum_nonneg fun i hi => (hu i hi).1)
          (by positivity)) (mul_le_mul ha hmb
            (Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hu j hj).1)
            (by positivity))
      _ = _ := by ring

end Window.Pairs
