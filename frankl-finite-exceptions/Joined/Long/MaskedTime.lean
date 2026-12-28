module

public import Joined.Long.FactorPhase

@[expose] public section

/-! The quantity recovered by the masked fields of §33.5. The paper compares the sum of the
fields with the stop `t` itself. For a sum over a finite range this leaves an error of
order `|t|` times the tail of the acceptance probabilities, which need not tend to zero.
With the same mask on both sums the main term is exactly `maskedTime`, and its increments
are those of `t` up to a factor `1 + o(1)`. -/

open Finset
open scoped BigOperators

namespace WindowLong

/-- `Σ_z m(z) (I(z - t) - I(z))` over a window of aggregate offsets. -/
noncomputable def maskedTime (m I : ℤ → ℝ) (N : ℤ) (t : ℤ) : ℝ :=
  ∑ z ∈ Icc (-N) N, m z * (I (z - t) - I z)

theorem sum_step_eq (I : ℤ → ℝ) (t p : ℤ) (n : ℕ) :
    ∑ z ∈ Icc p (p + n), (I (z - (t + 1)) - I (z - t)) = I (p - t - 1) - I (p + n - t) := by
  induction n with
  | zero => simp [sub_sub]
  | succ n ih =>
    have h : Icc p (p + (n + 1 : ℕ)) = insert (p + (n + 1 : ℕ)) (Icc p (p + n)) := by
      ext z; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp), ih]
    have e : p + ((n + 1 : ℕ) : ℤ) - (t + 1) = p + n - t := by push_cast; ring
    rw [e]; ring

/-- One step of the masked time. -/
theorem masked_time_step {m I : ℤ → ℝ} {N H : ℤ} {ε : ℝ} (hI : Antitone I)
    (hI1 : ∀ z, I z ∈ Set.Icc (0:ℝ) 1) (hm : ∀ z, m z ∈ Set.Icc (0:ℝ) 1)
    (hm1 : ∀ z, |z| ≤ 2 * H → m z = 1) (hH : 0 ≤ H) (hN : 2 * H ≤ N)
    (hlo : 1 - ε ≤ I (-H)) (hhi : I H ≤ ε) {t : ℤ} (ht : -H ≤ t) (ht' : t + 1 ≤ H) :
    |maskedTime m I N (t + 1) - maskedTime m I N t - 1| ≤ 2 * ε := by
  have e : maskedTime m I N (t + 1) - maskedTime m I N t =
      ∑ z ∈ Icc (-N) N, m z * (I (z - (t + 1)) - I (z - t)) := by
    unfold maskedTime
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h0 (z : ℤ) : 0 ≤ I (z - (t + 1)) - I (z - t) := sub_nonneg.mpr (hI (by omega))
  have hsum (M : ℤ) (hM : 0 ≤ M) : ∑ z ∈ Icc (-M) M, (I (z - (t + 1)) - I (z - t)) =
      I (-M - t - 1) - I (M - t) := by
    have := sum_step_eq I t (-M) (2 * M).toNat
    rwa [Int.toNat_of_nonneg (by omega), show -M + 2 * M = M by ring] at this
  rw [e]
  have hup : ∑ z ∈ Icc (-N) N, m z * (I (z - (t + 1)) - I (z - t)) ≤ 1 := by
    refine (sum_le_sum fun z _ => mul_le_of_le_one_left (h0 z) (hm z).2).trans ?_
    rw [hsum N (by omega)]
    linarith [(hI1 (-N - t - 1)).2, (hI1 (N - t)).1]
  have hdown : 1 - 2 * ε ≤ ∑ z ∈ Icc (-N) N, m z * (I (z - (t + 1)) - I (z - t)) := by
    have h1 : ∑ z ∈ Icc (-(2 * H)) (2 * H), (I (z - (t + 1)) - I (z - t)) ≤
        ∑ z ∈ Icc (-N) N, m z * (I (z - (t + 1)) - I (z - t)) := by
      refine le_trans (le_of_eq (sum_congr rfl fun z hz => ?_))
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) hN)
          fun z _ _ => mul_nonneg (hm z).1 (h0 z))
      rw [hm1 z (abs_le.mpr (mem_Icc.mp hz)), one_mul]
    rw [hsum (2 * H) (by omega)] at h1
    have h2 : I (-H) ≤ I (-(2 * H) - t - 1) := hI (by omega)
    have h3 : I (2 * H - t) ≤ I H := hI (by omega)
    linarith
  rw [abs_le]; constructor <;> linarith [(hI1 H).1]

/-- The increments of the masked time over `|t| ≤ H` are those of `t` up to `1 + O(ε)`. -/
theorem masked_time_near {m I : ℤ → ℝ} {N H : ℤ} {ε R : ℝ} (hI : Antitone I)
    (hI1 : ∀ z, I z ∈ Set.Icc (0:ℝ) 1) (hm : ∀ z, m z ∈ Set.Icc (0:ℝ) 1)
    (hm1 : ∀ z, |z| ≤ 2 * H → m z = 1) (hH : 0 ≤ H) (hN : 2 * H ≤ N)
    (hlo : 1 - ε ≤ I (-H)) (hhi : I H ≤ ε) (hR : ∀ t : ℤ, |(t:ℝ)| ≤ R → |t| ≤ H) :
    NearIdentity (maskedTime m I N) R (2 * ε) := by
  have key (t : ℤ) (n : ℕ) (h1 : -H ≤ t) (h2 : t + n ≤ H) :
      |maskedTime m I N (t + n) - maskedTime m I N t - n| ≤ 2 * ε * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := ih (by push_cast at h2; omega)
      have h4 := masked_time_step hI hI1 hm hm1 hH hN hlo hhi (t := t + n) (by omega)
        (by push_cast at h2; omega)
      rw [show t + ((n + 1 : ℕ) : ℤ) = t + n + 1 by push_cast; ring]
      push_cast
      rw [abs_le] at h3 h4 ⊢
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  intro s t hs ht
  have hs' := abs_le.mp (hR s hs)
  have ht' := abs_le.mp (hR t ht)
  rcases le_total t s with h | h
  · have h1 := key t (s - t).toNat ht'.1 (by omega)
    have h2 : ((s - t).toNat : ℤ) = s - t := Int.toNat_of_nonneg (by omega)
    have h3 : (((s - t).toNat : ℕ) : ℝ) = ((s - t : ℤ) : ℝ) := by exact_mod_cast h2
    rw [h2, h3, add_sub_cancel] at h1
    rwa [abs_of_nonneg (show (0:ℝ) ≤ ((s - t : ℤ) : ℝ) by exact_mod_cast (by omega : 0 ≤ s - t))]
  · have h1 := key s (t - s).toNat hs'.1 (by omega)
    have h2 : ((t - s).toNat : ℤ) = t - s := Int.toNat_of_nonneg (by omega)
    have h3 : (((t - s).toNat : ℕ) : ℝ) = ((t - s : ℤ) : ℝ) := by exact_mod_cast h2
    rw [h2, h3, add_sub_cancel] at h1
    have h4 : ((s - t : ℤ) : ℝ) = -((t - s : ℤ) : ℝ) := by push_cast; ring
    rw [h4, abs_neg, abs_of_nonneg
      (show (0:ℝ) ≤ ((t - s : ℤ) : ℝ) by exact_mod_cast (by omega : 0 ≤ t - s)), sub_neg_eq_add]
    rwa [show maskedTime m I N s - maskedTime m I N t + ((t - s : ℤ) : ℝ) =
      -(maskedTime m I N t - maskedTime m I N s - ((t - s : ℤ) : ℝ)) by ring, abs_neg]

end WindowLong
