module

public import WeightedLimits

@[expose] public section

open Finset Real
noncomputable section
namespace AllColours.Large

def term (n i : ℕ) (x y : ℝ) := x^i*y^(n-i)*n.choose i

private lemma adjacent {n i : ℕ} (h : i+1 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    term n (i+1) x y ≤ term n i x y + term n (i+2) x y := by
  have h1 : (n.choose (i+1):ℝ)*(i+1) = n.choose i * ((n:ℝ)-i) := by
    exact_mod_cast (show (n.choose (i+1):ℝ)*(↑(i+1:ℕ):ℝ) = n.choose i * ((n:ℝ)-i) by
      rw [← Nat.cast_sub (by omega : i ≤ n)]
      exact_mod_cast Nat.choose_succ_right_eq n i)
  have h2 : (n.choose (i+2):ℝ)*(i+2) = n.choose (i+1) * ((n:ℝ)-i-1) := by
    have e := congrArg Nat.cast (Nat.choose_succ_right_eq n (i+1)) (β := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le] at e
    push_cast at e
    linarith
  have hc : (n.choose (i+1):ℝ)^2 ≤ 4*n.choose i*n.choose (i+2) := by
    have hn : (i:ℝ)+1 < n := by exact_mod_cast h
    have h3 : (n.choose (i+1):ℝ)*((i:ℝ)+1) ≤ 2*n.choose i*((n:ℝ)-i-1) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (i:ℝ)+2 ≤ n by exact_mod_cast h)
        (Nat.cast_nonneg (α := ℝ) (n.choose i))]
    have h4 : (n.choose (i+1):ℝ)*((n:ℝ)-i-1) ≤ 2*n.choose (i+2)*((i:ℝ)+1) := by
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*((n:ℝ)-i-1) from
      mul_pos (by positivity) (by linarith))
    linarith only [mul_le_mul h3 h4 (mul_nonneg (by positivity) (by linarith)) (by linarith)]
  apply le_of_sq_le_sq _ (by unfold term; positivity)
  refine le_trans ?_ (show 4*term n i x y * term n (i+2) x y ≤ _ by
    nlinarith only [sq_nonneg (term n i x y - term n (i+2) x y)])
  have hpow : (x^(i+1)*y^(n-(i+1)))^2 = (x^i*y^(n-i))*(x^(i+2)*y^(n-(i+2))) := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_mul_mul_comm,← pow_add,← pow_add]
    congr 2 <;> omega
  unfold term
  rw [mul_pow,hpow]
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (x^i*y^(n-i))*(x^(i+2)*y^(n-(i+2))) by positivity)]

theorem peak {n i : ℕ} (hi : 2 ≤ i) (hn : i ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x ≤ 18/25*(x+y)) :
    term n i x y ≤ 13/25*(x+y)^n := by
  rcases hn.eq_or_lt with rfl|h
  · simp only [term,tsub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
    apply le_trans (pow_le_pow_left₀ hx hp i)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 18/25)
      (by norm_num) hi).trans (by norm_num)) (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hs : ({j,j+1,j+2} : Finset ℕ) ⊆ range (n+1) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    exact mem_range.mpr (by omega)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => term n i x y) hs
    (fun _ _ _ => by unfold term; positivity)
  rw [sum_insert (by simp),sum_insert (by simp),sum_singleton] at hh
  have eq : (∑ i ∈ range (n+1), term n i x y) = (x+y)^n := by rw [add_pow]; rfl
  rw [eq] at hh
  linarith only [hh,adjacent h hx hy,pow_nonneg (add_nonneg hx hy) n]

end AllColours.Large
