module

public import Joined.Tree.RepartitionBootstrap

@[expose] public section

open Finset

namespace WindowTree

private theorem repartition_exists_power_gt (x : ℝ) :
    ∃ n : ℕ, x < (2 : ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x-1)
  refine ⟨n,?_⟩
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) n
  norm_num at h
  linarith only [h,hn]

private theorem repartition_exists_exponent_gt (x : ℝ) :
    ∃ n : ℕ, x < (5/4 : ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(x-1))
  refine ⟨n,?_⟩
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/4 by norm_num) n
  have h' : (1 : ℝ)+1/4 = 5/4 := by norm_num
  rw [h'] at h
  linarith only [h,hn]

/-- The repartition iteration only needs all fixed upper-tail
powers. In each round choose the positive power after choosing the
improved decay exponent, using the positive side of §22.4. -/
theorem repartition_family_all_powers {ι : Type*} (d : ι → ℕ → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : ∀ i k, 0 ≤ d i k) (hpoly : ∀ i k, d i k ≤ A/((k : ℝ)+1))
    (hrec : ∀ a : ℕ, ∀ p : ℝ, ∃ F E : ℝ, 0 ≤ F ∧ 0 ≤ E ∧
      ∀ i, ∀ k : ℕ, 5 ≤ k →
        let b : ℕ := 2^a
        d i k ≤ C*(d i (k-1)*d i (k/2-1))^(5/8 : ℝ) +
          (b : ℝ)⁻¹ * Real.sqrt (d i k*d i (k/2)) +
          F*(d i (k/(8*b)))^2 + E/((k : ℝ)+1)^p) :
    ∀ p : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i k, d i k ≤ B/((k : ℝ)+1)^p := by
  have hIter (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i k, d i k ≤ B/((k : ℝ)+1)^((5/4 : ℝ)^n) := by
    induction n with
    | zero => exact ⟨A,hA,by simpa only [pow_zero,Real.rpow_one] using hpoly⟩
    | succ n ih =>
      obtain ⟨B,hB,hpoly'⟩ := ih
      let p := (5/4 : ℝ)^n
      have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
      obtain ⟨a,ha⟩ := repartition_exists_power_gt (2*(2 : ℝ)^(5*p/4 : ℝ))
      let b : ℕ := 2^a
      have hb : 0 < b := by dsimp [b]; positivity
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hab : (2 : ℝ)*2^(5*p/4 : ℝ) ≤ b := by
        dsimp [b]
        exact le_of_lt (by exact_mod_cast ha)
      have hcoef : ((b : ℝ)⁻¹)^2*(2 : ℝ)^(5*p/4 : ℝ) ≤ 1/2 := by
        rw [inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [mul_comm _ (2 : ℝ), one_mul]
        exact hab.trans (by
          have h : (1 : ℝ) ≤ b := by exact_mod_cast hb
          nlinarith only [mul_le_mul_of_nonneg_right h hbR.le])
      obtain ⟨F,E,hF,hE,h⟩ := hrec a (5*p/4)
      let v := 5*p/4
      let G := C*((2 : ℝ)^p*B*((3 : ℝ)^p*B))^(5/8 : ℝ)+F*((8*b : ℝ)^p*B)^2+E
      let D := 4*G+B*(5 : ℝ)^v
      refine ⟨D,by dsimp [D,G]; positivity,?_⟩
      rw [pow_succ, show (5/4 : ℝ)^n*(5/4) = 5*p/4 by dsimp [p]; ring]
      intro i
      exact (repartition_improve_power_uniform (d i) p B C F E b hp hB hC hF hE hb hcoef
        (hd i) (hpoly' i) (h i)).2
  intro p
  obtain ⟨n,hn⟩ := repartition_exists_exponent_gt p
  obtain ⟨B,hB,h⟩ := hIter n
  refine ⟨B,hB,fun i k => (h i k).trans ?_⟩
  have hx : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  exact div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos (by positivity) p)
    (Real.rpow_le_rpow_of_exponent_le hx hn.le)


/-- Specialize the uniform bootstrap to a single limiting sequence. -/
theorem repartition_all_powers_polynomial (d : ℕ → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : ∀ k, 0 ≤ d k) (hpoly : ∀ k, d k ≤ A/((k : ℝ)+1))
    (hrec : ∀ a : ℕ, ∀ p : ℝ, ∃ F E : ℝ, 0 ≤ F ∧ 0 ≤ E ∧
      ∀ k : ℕ, 5 ≤ k →
        let b : ℕ := 2^a
        d k ≤ C*(d (k-1)*d (k/2-1))^(5/8 : ℝ) +
          (b : ℝ)⁻¹ * Real.sqrt (d k*d (k/2)) +
          F*(d (k/(8*b)))^2 + E/((k : ℝ)+1)^p) :
    ∀ p : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k, d k ≤ B/((k : ℝ)+1)^p := by
  intro p
  obtain ⟨B,hB,h⟩ := repartition_family_all_powers (fun (_ : Unit) => d) A C hA hC
    (fun _ => hd) (fun _ => hpoly) (fun a p => by
      obtain ⟨F,E,hF,hE,h⟩ := hrec a p
      exact ⟨F,E,hF,hE,fun _ => h⟩) p
  exact ⟨B,hB,h ()⟩

end WindowTree
