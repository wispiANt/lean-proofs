module

public import FixedProof.Last.Cutoff
public import FixedProof.LayerReplacement

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

private theorem sum_offset_decay {S : ℝ} (hS : 1 ≤ S) (s : Finset ℤ)
    (M : ℕ) (hM : ∀ j ∈ s, j.natAbs < M) :
    (∑ j ∈ s, 1 / (1 + (j.natAbs : ℝ) / S) ^ 2) ≤ 4 * S := by
  have S0 : 0 < S := by linarith
  let f (k : ℕ) := 1 / (1 + (k : ℝ) / S) ^ 2
  have hf (k : ℕ) : 0 < 1 + (k : ℝ) / S := by positivity
  have hr := Cut.sum_tail hS (C := 1) one_pos.le 0 M f (by
    intro k _
    dsimp [f]
    rw [one_div_mul_cancel (pow_ne_zero _ (hf k).ne')])
  have hsum : (∑ k ∈ range M, f k) ≤ 2 * S := by simpa using hr
  have bound (t : Finset ℤ) (ht : t ⊆ s) (hi : Set.InjOn Int.natAbs (↑t : Set ℤ)) :
      (∑ j ∈ t, f j.natAbs) ≤ 2 * S :=
    (sum_le_sum_of_injOn Int.natAbs hi
      (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (hM j (ht hj)))
      (fun _ _ => le_rfl) (fun _ _ _ => by dsimp [f]; positivity)).trans hsum
  have pos := bound (s.filter (0 ≤ ·)) (filter_subset _ _) (by
    intro a ha b hb hab
    have a0 := (mem_filter.mp ha).2
    have b0 := (mem_filter.mp hb).2
    rw [← Int.natAbs_of_nonneg a0, ← Int.natAbs_of_nonneg b0, hab])
  have neg := bound (s.filter (fun j => ¬ 0 ≤ j)) (filter_subset _ _) (by
    intro a ha b hb hab
    have a0 : a ≤ 0 := le_of_lt (lt_of_not_ge (mem_filter.mp ha).2)
    have b0 : b ≤ 0 := le_of_lt (lt_of_not_ge (mem_filter.mp hb).2)
    have e : (a.natAbs : ℤ) = (b.natAbs : ℤ) := by rw [hab]
    rw [Int.ofNat_natAbs_of_nonpos a0, Int.ofNat_natAbs_of_nonpos b0] at e
    exact neg_injective e)
  change (∑ j ∈ s, f j.natAbs) ≤ _
  rw [← sum_filter_add_sum_filter_not s (0 ≤ ·)]
  linarith

set_option maxHeartbeats 1000000 in
/-- Quantitative in-window replacement for Lemma 61. The weight drift is
linear in the rank offset, and the score increment is controlled in
mean square. A sixth-power bound on the layer defect pays for both. -/
theorem in_window_pairing {n m : ℕ} (s : Finset ℤ) (M : ℕ)
    (hM : ∀ j ∈ s, j.natAbs < M)
    (W : ℤ → ℝ) (p z : ℤ → Equiv.Perm (Fin n) → ℝ)
    (z₀ : Equiv.Perm (Fin n) → ℝ)
    {S D E Q R : ℝ} (hS : 1 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hw : ∀ j ∈ s, |W j - 1| ≤ D * j.natAbs)
    (hp : ∀ j ∈ s, avg n m (fun σ => (p j σ) ^ 2) ≤ Q / (1 + (j.natAbs : ℝ) / S) ^ 6)
    (hz : ∀ j ∈ s, avg n m (fun σ => (z j σ) ^ 2) ≤ R ^ 2)
    (hd : ∀ j ∈ s, avg n m (fun σ => (z j σ - z₀ σ) ^ 2) ≤ R ^ 2 * (E * j.natAbs)) :
    |(∑ j ∈ s, W j * avg n m (fun σ => p j σ * z j σ)) -
        ∑ j ∈ s, avg n m (fun σ => p j σ * z₀ σ)| ≤
      4 * S * (√Q * R * (D * S + √(E * S))) := by
  have S0 : 0 < S := by linarith
  have C0 : 0 ≤ √Q * R * (D * S + √(E * S)) := by positivity
  refine (layer_pairing_replacement s W p z z₀).trans ?_
  calc
    _ ≤ ∑ j ∈ s, (√Q * R * (D * S + √(E * S))) *
        (1 / (1 + (j.natAbs : ℝ) / S) ^ 2) := by
      refine sum_le_sum fun j hj => ?_
      let k : ℝ := j.natAbs
      let x := 1 + k / S
      have k0 : 0 ≤ k := by positivity
      have x1 : 1 ≤ x := by dsimp [x]; exact le_add_of_nonneg_right (by positivity)
      have xp : 0 < x := by linarith
      have kx : k ≤ S * x := by
        dsimp [x]
        have eq : S * (k / S) = k := by field_simp
        rw [mul_add, mul_one, eq]
        linarith
      have kxx : k ≤ S * x ^ 2 := kx.trans (by
        apply mul_le_mul_of_nonneg_left _ S0.le
        nlinarith [mul_nonneg xp.le (sub_nonneg.mpr x1)])
      have p0 : 0 ≤ avg n m (fun σ => (p j σ) ^ 2) := by
        exact avg_nonneg fun σ _ => sq_nonneg _
      have b₁ : √(avg n m (fun σ => (p j σ) ^ 2) * avg n m (fun σ => (z j σ) ^ 2)) ≤
          √Q * R / x ^ 3 := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        calc
          _ ≤ (Q / x ^ 6) * R ^ 2 :=
            mul_le_mul (hp j hj) (hz j hj) (by exact avg_nonneg fun σ _ => sq_nonneg _) (by positivity)
          _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt hQ, ← pow_mul]; ring
      have b₂ : √(avg n m (fun σ => (p j σ) ^ 2) *
            avg n m (fun σ => (z j σ - z₀ σ) ^ 2)) ≤
          √Q * R * √(E * S) / x ^ 2 := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        have step : R ^ 2 * (E * k) ≤ R ^ 2 * (E * (S * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kxx hE) (sq_nonneg _)
        calc
          _ ≤ (Q / x ^ 6) * (R ^ 2 * (E * (S * x ^ 2))) :=
            mul_le_mul (hp j hj) ((hd j hj).trans step)
              (by exact avg_nonneg fun σ _ => sq_nonneg _) (by positivity)
          _ = _ := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt (by positivity)]
            field_simp
      change _ ≤ _ * (1 / x ^ 2)
      calc
        _ ≤ (D * (S * x)) * (√Q * R / x ^ 3) + √Q * R * √(E * S) / x ^ 2 :=
          add_le_add (mul_le_mul ((hw j hj).trans (mul_le_mul_of_nonneg_left kx hD))
            b₁ (Real.sqrt_nonneg _) (by positivity)) b₂
        _ = _ := by field_simp
    _ = (√Q * R * (D * S + √(E * S))) *
        ∑ j ∈ s, 1 / (1 + (j.natAbs : ℝ) / S) ^ 2 := by rw [mul_sum]
    _ ≤ _ := by
      rw [mul_comm (4 * S)]
      exact mul_le_mul_of_nonneg_left (sum_offset_decay hS s M hM) C0

end Last
