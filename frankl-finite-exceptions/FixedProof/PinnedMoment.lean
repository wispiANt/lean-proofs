module

public import FixedProof.MarkedSubset

@[expose] public section

open Finset LastTools

namespace Last.Signs

theorem add_fourth_bound (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h := pow_le_pow_left₀ (sq_nonneg (a + b)) sq 2
  nlinarith only [h, sq_nonneg (a ^ 2 - b ^ 2)]

/-- Uniform fourth-moment bound for the sum of a centered score under a
prescribed-label law. The order of `V` is the sampling fraction times
the squared norm of the score. -/
theorem pinned_fourth {α : Type*} [DecidableEq α] {I G : Finset α} {k : ℕ}
    (hI : 1 < I.card) (hG : G ⊆ I) (hG₀ : G.Nonempty)
    (hk₀ : 0 < k) (hk : k ≤ I.card) (c : α → ℝ)
    (centre : ∑ x ∈ I, c x = 0) {A V : ℝ} (A₀ : 0 ≤ A)
    (bound : ∀ x ∈ I, |c x| ≤ A)
    (hV : (k : ℝ) / I.card * (∑ x ∈ I, c x ^ 2) ≤ V) :
    smean I k (fun H => labelDensity I G k H * (∑ x ∈ H, c x) ^ 4) ≤
      8 * (momC 4 * (V ^ 2 + 4 * A ^ 2 * V) + A ^ 4) := by
  let upper := 8 * (momC 4 * (V ^ 2 + 4 * A ^ 2 * V) + A ^ 4)
  have one (x : α) (hx : x ∈ G) :
      smean (I.erase x) (k - 1) (fun H => (∑ z ∈ insert x H, c z) ^ 4) ≤ upper := by
    let J := I.erase x
    let a := c x / J.card
    let c' := fun z => c z + a
    have hj : 0 < J.card := by dsimp [J]; rw [card_erase_of_mem (hG hx)]; omega
    have hj₁ : (1 : ℝ) ≤ J.card := by exact_mod_cast hj
    have hj₀ : (0 : ℝ) < J.card := by exact_mod_cast hj
    have hci : (I.card : ℝ) = J.card + 1 := by
      dsimp [J]
      rw [card_erase_of_mem (hG hx), Nat.cast_sub (by omega : 1 ≤ I.card)]
      push_cast
      ring
    have fit : k - 1 ≤ J.card := by dsimp [J]; rw [card_erase_of_mem (hG hx)]; omega
    have cx := bound x (hG hx)
    have hca : |a| ≤ A := by
      rw [show a = c x / J.card from rfl, abs_div, abs_of_pos hj₀]
      exact (div_le_self (abs_nonneg _) hj₁).trans cx
    have sum : ∑ z ∈ J, c z = -c x := by dsimp [J]; rw [sum_erase_eq_sub (hG hx), centre, zero_sub]
    have prod : (J.card : ℝ) * a = c x := by dsimp [a]; field_simp
    have centre' : ∑ z ∈ J, c' z = 0 := by
      simp only [c', sum_add_distrib, sum_const, nsmul_eq_mul, sum, prod, neg_add_cancel]
    have bound' (z : α) (hz : z ∈ J) : |c' z| ≤ 2 * A := by
      have hc := bound z (mem_erase.mp hz).2
      dsimp [c']
      linarith only [abs_add_le (c z) a, hc, hca]
    have energy : ∑ z ∈ J, c' z ^ 2 ≤ ∑ z ∈ I, c z ^ 2 := by
      have eq (z : α) : c' z ^ 2 = c z ^ 2 + 2 * a * c z + a ^ 2 := by dsimp [c']; ring
      simp only [eq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum]
      have eq' : (J.card : ℝ) * a ^ 2 = a * c x := by linear_combination a * prod
      rw [eq', show (∑ z ∈ J, c z ^ 2) = (∑ z ∈ I, c z ^ 2) - c x ^ 2 by
        dsimp [J]; rw [sum_erase_eq_sub (hG hx)]]
      have nn : 0 ≤ a * c x := by rw [← prod]; nlinarith [sq_nonneg a]
      nlinarith only [nn, sq_nonneg (c x)]
    let q := ((k - 1 : ℕ) : ℝ) / J.card
    have q₀ : 0 ≤ q := by dsimp [q]; positivity
    have q₁ : q ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast fit) hj₀.le
    have qk : q ≤ (k : ℝ) / I.card := by
      dsimp [q]
      rw [hci, Nat.cast_sub hk₀, Nat.cast_one, div_le_div_iff₀ hj₀ (by positivity)]
      have fit' : ((k - 1 : ℕ) : ℝ) ≤ J.card := by exact_mod_cast fit
      rw [Nat.cast_sub hk₀, Nat.cast_one] at fit'
      nlinarith only [fit']
    let W := q * (∑ z ∈ J, c' z ^ 2)
    have W₀ : 0 ≤ W := mul_nonneg q₀ (sum_nonneg fun _ _ => sq_nonneg _)
    have WV : W ≤ V :=
      (mul_le_mul qk energy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans hV
    have hmom : smean J (k - 1) (fun H => (∑ z ∈ H, c' z) ^ 4) ≤
        momC 4 * (V ^ 2 + 4 * A ^ 2 * V) := by
      have base := smean_abs_rpow fit centre' (show 0 ≤ 2 * A by positivity) bound'
        (s := (4 : ℝ)) (by norm_num)
      change smean J (k - 1) (fun H => |∑ z ∈ H, c' z| ^ (4 : ℝ)) ≤
        momC 4 * (√W ^ (4 : ℝ) + W * (2 * A) ^ ((4 : ℝ) - 2)) at base
      have even (z : ℝ) : |z| ^ (4 : ℝ) = z ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      have sqrt_four : √W ^ (4 : ℝ) = W ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt W₀]
      simp only [even, sqrt_four, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two] at base
      refine base.trans (mul_le_mul_of_nonneg_left ?_ (momC_pos 4).le)
      have hW₂ := pow_le_pow_left₀ W₀ WV 2
      have hmul := mul_le_mul_of_nonneg_left WV (sq_nonneg A)
      nlinarith only [hW₂, hmul]
    let b := (1 - q) * c x
    have bcap : |b| ≤ A := by
      rw [show b = (1 - q) * c x from rfl, abs_mul, abs_of_nonneg (sub_nonneg.mpr q₁)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans cx
    have point (H : Finset α) (hH : H ⊆ J) (hcard : H.card = k - 1) :
        (∑ z ∈ insert x H, c z) ^ 4 ≤ 8 * ((∑ z ∈ H, c' z) ^ 4 + A ^ 4) := by
      have split : (∑ z ∈ insert x H, c z) = (∑ z ∈ H, c' z) + b := by
        rw [sum_insert (fun hxH => notMem_erase _ _ (hH hxH))]
        simp only [c', sum_add_distrib, sum_const, nsmul_eq_mul, hcard, b]
        have eq : ((k - 1 : ℕ) : ℝ) * a = q * c x := by dsimp [a, q]; ring
        rw [eq]
        ring
      rw [split]
      have pow : b ^ 4 ≤ A ^ 4 := by
        simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg b) bcap 4
      exact (add_fourth_bound _ _).trans (by gcongr)
    refine (smean_mono point).trans ?_
    simp only [smean_mul_left, smean_add, smean_const fit]
    unfold upper
    gcongr
  rw [marked_subset hG hG₀ hk₀ hk]
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  calc
    _ ≤ (G.card : ℝ)⁻¹ * ∑ _x ∈ G, upper :=
      mul_le_mul_of_nonneg_left (sum_le_sum one) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ G₀.ne', one_mul]

end Last.Signs
