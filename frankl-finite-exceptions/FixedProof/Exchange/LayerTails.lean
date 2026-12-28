module

public import FixedProof.Exchange.Model
public import FixedProof.Scores.MaxA

@[expose] public section

/-! Layer error probabilities and their summable fourth roots.
The elementary summation lemmas are copied from Last/Cutoff, Last/Mean
and Scores/Tail in the scores package. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

theorem sum_Ioc_int (b L : ℕ) (f : ℤ → ℝ) : ∑ j ∈ Ioc (-(b : ℤ)) L, f j = ∑ l ∈ range b, f (-(l : ℤ)) + ∑ j ∈ range L, f ((j + 1 : ℕ) : ℤ) := by
  have e1 : Ioc (-(b : ℤ)) L = Ioc (-(b : ℤ)) 0 ∪ Ioc 0 (L : ℤ) := (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  rw [e1, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · refine sum_nbij' (fun j => (-j).toNat) (fun l => -(l : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ioc] at hj; rw [mem_range]; omega
    · intro l hl; rw [mem_range] at hl; rw [mem_Ioc]; omega
    · intro j hj; rw [mem_Ioc] at hj; omega
    · intro l _; omega
    · intro j hj; rw [mem_Ioc] at hj; congr 1; omega
  · refine sum_nbij' (fun j => (j - 1).toNat) (fun l => ((l + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ioc] at hj; rw [mem_range]; omega
    · intro l hl; rw [mem_range] at hl; rw [mem_Ioc]; omega
    · intro j hj; rw [mem_Ioc] at hj; omega
    · intro l _; omega
    · intro j hj; rw [mem_Ioc] at hj; congr 1; omega
theorem sum_inv_sq {S : ℝ} (hS : 1 ≤ S) (M : ℕ) : ∑ y ∈ range M, 1 / (S + y) ^ 2 ≤ 2 / S := by
  have key : ∑ y ∈ range M, 1 / (S + y) ^ 2 ≤ 2 / S - 2 / (S + M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ]
      have h0 : 1 ≤ S + M := by have : (0 : ℝ) ≤ M := by positivity
                                linarith
      have : 1 / (S + M) ^ 2 ≤ 2 / (S + M) - 2 / (S + (M + 1 : ℕ)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        obtain ⟨x, hx⟩ : ∃ x, x = S + M := ⟨_, rfl⟩
        rw [← hx] at h0 ⊢; rw [show S + (M + 1) = x + 1 by rw [hx]; ring]
        nlinarith [mul_pos (by linarith : 0 < x) (by linarith : 0 < x)]
      linarith
  have : 0 ≤ 2 / (S + M) := by positivity
  linarith
noncomputable def rh (θ : ℝ) (l : ℤ) : ℝ := min 1 (θ ^ 2 / (1 + |(l : ℝ)|) ^ 2)

theorem rh_nonneg (θ : ℝ) (l : ℤ) : 0 ≤ rh θ l := le_min zero_le_one (by positivity)
theorem rh_le (θ : ℝ) (l : ℤ) : rh θ l ≤ 1 := min_le_left _ _
theorem rh_one {θ : ℝ} {l : ℤ} (h : 1 + |(l : ℝ)| ≤ θ) : rh θ l = 1 := by
  refine min_eq_left ?_
  have : 0 < 1 + |(l : ℝ)| := by positivity
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ this.le h 2
theorem rh_mono {θ θ' k : ℝ} {l z : ℤ} (hθ : 0 ≤ θ) (hk : 0 ≤ k) (h : 1 + |(z : ℝ)| ≤ k * (1 + |(l : ℝ)|)) (h' : k * θ ≤ θ') :
    rh θ l ≤ rh θ' z := by
  refine min_le_min_left _ ?_
  have h1 : 0 < 1 + |(l : ℝ)| := by positivity
  have h2 : 0 < 1 + |(z : ℝ)| := by positivity
  rw [← div_pow, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_div_iff₀ h1 h2]
  calc θ * (1 + |(z : ℝ)|) ≤ θ * (k * (1 + |(l : ℝ)|)) := mul_le_mul_of_nonneg_left h hθ
    _ = k * θ * (1 + |(l : ℝ)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' h1.le

theorem sum_rh {θ : ℝ} (hθ : 1 ≤ θ) (A A' : ℤ) : ∑ l ∈ Ioc (-A) A', rh θ l ≤ 16 * θ := by
  let g : ℤ → ℝ := fun l => 4 * θ ^ 2 * (1 / ((θ + 1) + (l.natAbs : ℝ)) ^ 2)
  have h1 : ∀ l, rh θ l ≤ g l := by
    intro l
    have e : |(l : ℝ)| = (l.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [rh, g, e]
    set x : ℝ := 1 + (l.natAbs : ℝ)
    have hx : 0 < x := by positivity
    rw [show θ + 1 + (l.natAbs : ℝ) = θ + x by ring, mul_one_div]
    rcases le_total x θ with h | h
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (θ + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      nlinarith [sq_nonneg θ]
  have h0 : ∀ l, 0 ≤ g l := fun l => by positivity
  set N := A.natAbs + A'.natAbs + 1
  calc ∑ l ∈ Ioc (-A) A', rh θ l ≤ ∑ l ∈ Ioc (-A) A', g l := sum_le_sum fun l _ => h1 l
    _ ≤ ∑ l ∈ Ioc (-(N : ℤ)) N, g l := sum_le_sum_of_subset_of_nonneg (by intro l; simp only [mem_Ioc]; omega) fun l _ _ => h0 l
    _ = ∑ l ∈ range N, g (-(l : ℤ)) + ∑ j ∈ range N, g ((j + 1 : ℕ) : ℤ) := sum_Ioc_int N N g
    _ ≤ ∑ l ∈ range N, 4 * θ ^ 2 * (1 / ((θ + 1) + (l : ℝ)) ^ 2) + ∑ l ∈ range N, 4 * θ ^ 2 * (1 / ((θ + 1) + (l : ℝ)) ^ 2) := by
        refine add_le_add (le_of_eq (sum_congr rfl fun l _ => by simp [g])) (sum_le_sum fun l _ => ?_)
        simp only [g, Int.natAbs_natCast]
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)) (by positivity)
        push_cast; linarith
    _ ≤ 4 * θ ^ 2 * (2 / (θ + 1)) + 4 * θ ^ 2 * (2 / (θ + 1)) := by
        rw [← mul_sum]
        have := sum_inv_sq (S := θ + 1) (by linarith) N
        gcongr
    _ ≤ 16 * θ := by
        rw [← two_mul, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

noncomputable def layer {m N : ℕ} (f : Test m N) (l : ℤ)
    (X : Finset (Fin m)) (Y : Finset (Fin N)) : ℝ :=
  (if f l X Y then 1 else 0) - (if l ≤ 0 then 1 else 0)

theorem abs_layer_le {m N : ℕ} (f : Test m N) (l : ℤ) (X : Finset (Fin m)) (Y : Finset (Fin N)) :
    |layer f l X Y| ≤ 1 := by
  unfold layer
  split_ifs <;> norm_num

theorem cutoff_layer_sum {m N B L : ℕ} {K E : ℤ} (f : Test m N) (w : Orders m N) :
    (cutoff B L K E f w : ℝ) =
      -(B : ℝ) + (∑ l ∈ Ioc (-(B : ℤ)) L, (if l ≤ 0 then (1 : ℝ) else 0)) +
        ∑ l ∈ Ioc (-(B : ℤ)) L, layer f l (inside K l w) (outside E l w) := by
  unfold layer cutoff
  push_cast
  rw [sum_sub_distrib, ← sum_filter]
  have e : (∑ l ∈ (Ioc (-(B : ℤ)) L).filter (fun j => f j (inside K j w) (outside E j w)),
      (1 : ℝ)) = ((Ioc (-(B : ℤ)) L).filter (fun j => f j (inside K j w) (outside E j w))).card := by
    simp
  rw [sum_filter] at e
  rw [e]
  ring

theorem layer_quarter_sum {m N B L : ℕ} {K E : ℤ} {f : Test m N} {D : ℝ}
    (hD : 1 ≤ D) (nest : Nested B L f)
    (valid : ∀ j : ℤ, 1 - (B : ℤ) < j → j ≤ L →
      0 ≤ K + j - 1 ∧ K + j - 1 < m ∧ 0 ≤ E - j ∧ E - j < N)
    (mom : EE (fun w => |(cutoff B L K E f w : ℝ)| ^ 12) ≤ D ^ 12) :
    ∑ l ∈ Ioc (-(B : ℤ)) L,
      √(√(EE (fun w => layer f l (inside K l w) (outside E l w) ^ 2))) ≤ 32 * D := by
  refine (sum_le_sum (g := rh (2 * D)) fun l hl => ?_).trans
    ((sum_rh (θ := 2 * D) (by linarith) B L).trans_eq (by ring))
  obtain ⟨hlB, hlL⟩ := mem_Ioc.1 hl
  let Z : Orders m N → ℝ := fun w => layer f l (inside K l w) (outside E l w)
  let p := EE (fun w => Z w ^ 2)
  let z := √(√p)
  have hp0 : 0 ≤ p := EE_nonneg fun _ => sq_nonneg _
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have zp : z ^ 4 = p := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]
    dsimp [z]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp0]
  have p1 : p ≤ 1 := by
    rw [← EE_const (Ω := Orders m N) 1]
    exact EE_mono fun w => by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_layer_le f _ _ _) 2).trans_eq (by norm_num)
  have z1 : z ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 p1)
  let t := 1 + |(l : ℝ)|
  have t0 : 0 < t := by dsimp [t]; positivity
  have point (w : Orders m N) : Z w ^ 2 * t ^ 12 ≤ (2 * |(cutoff B L K E f w : ℝ)|) ^ 12 := by
    have equiv := cutoff_iff nest w valid hlB hlL
    have bound_pos (h : 0 < l) (hf : f l (inside K l w) (outside E l w)) :
        t ≤ 2 * |(cutoff B L K E f w : ℝ)| := by
      have ht := equiv.2 hf
      have tpos : (0 : ℝ) < cutoff B L K E f w := by exact_mod_cast h.trans_le ht
      have hi : (1 : ℝ) ≤ l := by exact_mod_cast (show (1 : ℤ) ≤ l by omega)
      dsimp [t]
      rw [abs_of_nonneg tpos.le, abs_of_nonneg (by linarith : (0 : ℝ) ≤ l)]
      exact (show (1 : ℝ) + l ≤ 2 * (l : ℝ) by linarith).trans
        (by gcongr)
    have bound_neg (h : l ≤ 0) (hf : ¬ f l (inside K l w) (outside E l w)) :
        t ≤ 2 * |(cutoff B L K E f w : ℝ)| := by
      have ht := lt_of_not_ge (fun le => hf (equiv.1 le))
      have hti : cutoff B L K E f w + 1 ≤ l := by omega
      have hc : ((cutoff B L K E f w : ℤ) : ℝ) + 1 ≤ l := by exact_mod_cast hti
      have hlr : (l : ℝ) ≤ 0 := by exact_mod_cast h
      dsimp [t]
      rw [abs_of_nonpos hlr, abs_of_nonpos (by linarith : (cutoff B L K E f w : ℝ) ≤ 0)]
      linarith
    dsimp [Z, layer]
    split_ifs with hf hs hs
    · simp
    · simpa only [sub_zero, one_pow, one_mul] using pow_le_pow_left₀ t0.le (bound_pos (lt_of_not_ge hs) hf) 12
    · have b := pow_le_pow_left₀ t0.le (bound_neg hs hf) 12
      simpa using b
    · simp
  have pt : p * t ^ 12 ≤ (2 * D) ^ 12 := by
    have lhs : EE (fun w => Z w ^ 2 * t ^ 12) = p * t ^ 12 := expect_mul
      (s := univ) (fun w => Z w ^ 2) (t ^ 12) |>.symm
    have rhs := EE_mono point
    rw [lhs] at rhs
    simp_rw [mul_pow, EE_mul] at rhs
    exact rhs.trans (by rw [mul_pow]; gcongr)
  have zt : z * t ^ 3 ≤ (2 * D) ^ 3 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc
      _ = p * t ^ 12 := by rw [mul_pow, zp]; ring
      _ ≤ (2 * D) ^ 12 := pt
      _ = _ := by ring
  rcases le_total t (2 * D) with ht | ht
  · exact (z1.trans_eq (rh_one ht).symm)
  · refine le_min z1 ?_
    change z ≤ (2 * D) ^ 2 / t ^ 2
    rw [le_div_iff₀ (by positivity)]
    have x : (2 * D) ^ 3 ≤ (2 * D) ^ 2 * t := by rw [pow_succ]; gcongr
    apply le_of_mul_le_mul_right _ t0
    calc z * t ^ 2 * t = z * t ^ 3 := by ring
      _ ≤ _ := zt.trans x

end Exchange
