module

public import FixedProof.Locate.Slice
public import FixedProof.LastTools.Stein

@[expose] public section

/-! Lemma 51 (regression). -/

open Finset LastTools
open scoped BigOperators

namespace Locate
variable {n d : ℕ}

lemma sum_mul_le_norm {ι : Type*} (s : Finset ι) (f g : ι → ℝ) : ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt s f g

lemma lin_add (c e : Fin n → ℝ) (s : ℝ) (X : Finset (Fin n)) :
    Last.lin (fun x => c x + s * e x) X = Last.lin c X + s * Last.lin e X := by
  unfold Last.lin; rw [sum_add_distrib, mul_sum]

lemma half_mul (c : Fin n → ℝ) (X : Finset (Fin n)) : half c X * Last.lin c X = max (Last.lin c X) 0 := by
  unfold half; split_ifs with h
  · rw [one_mul, max_eq_left h]
  · rw [zero_mul, max_eq_right (not_le.1 h).le]

lemma half_mem (c : Fin n → ℝ) (X : Finset (Fin n)) : 0 ≤ half c X ∧ half c X ≤ 1 := by unfold half; split_ifs <;> norm_num

lemma half_mul_le (c e : Fin n → ℝ) (X : Finset (Fin n)) : half c X * Last.lin e X ≤ max (Last.lin e X) 0 := by
  unfold half; split_ifs
  · rw [one_mul]; exact le_max_left _ _
  · rw [zero_mul]; exact le_max_right _ _

/-- for a test with values in `[0, 1]` the difference with `H_c` has the sign opposite to `c(X)` -/
lemma sub_half_mul (c : Fin n → ℝ) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (X : Finset (Fin n)) :
    (f X - half c X) * Last.lin c X = -(|f X - half c X| * |Last.lin c X|) := by
  unfold half; split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonpos (by linarith [(hf X).2])]; ring
  · rw [abs_of_neg (not_le.1 h), abs_of_nonneg (by linarith [(hf X).1])]; ring

/-- `κ₁ = √(vf / 2π)` -/
noncomputable def kap (n d : ℕ) : ℝ := √(vf n d) * phi 0

lemma phi_zero_bounds : 0 < phi 0 ∧ phi 0 ≤ 1 / 2 := by
  have h : phi 0 = 1 / √(2 * Real.pi) := by simp [phi]
  have hp := Real.pi_gt_three
  have h2 : (2 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith)
  rw [h]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h2⟩

lemma kap_pos (h0 : 0 < d) (h : d < n) : 0 < kap n d := mul_pos (Real.sqrt_pos.2 (vf_pos h0 h)) phi_zero_bounds.1

lemma kap_le (h : d ≤ n) (h2 : 2 ≤ n) : kap n d ≤ 1 / 2 := by
  have h1 : √(vf n d) ≤ 1 := Real.sqrt_le_one.2 (vf_le_one h h2)
  have := phi_zero_bounds
  unfold kap; nlinarith [Real.sqrt_nonneg (vf n d)]

lemma Dir.entries {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) : 0 < γ ∧ ∑ x, c x ^ 4 ≤ γ ^ 2 ∧ ∑ x, |c x| ^ 3 ≤ γ ∧ 1 ≤ n * γ ^ 2 := by
  have h0 : 0 ≤ γ := by
    by_contra h
    have : ∀ x, c x = 0 := fun x => absurd ((abs_nonneg _).trans (hc.le x)) h
    have h1 := hc.norm
    simp [this] at h1
  have h3 : 1 ≤ n * γ ^ 2 := by
    rw [← hc.norm]
    refine (sum_le_sum fun x _ => show c x ^ 2 ≤ γ ^ 2 from sq_le_sq' (abs_le.1 (hc.le x)).1 (abs_le.1 (hc.le x)).2).trans_eq ?_
    simp
  refine ⟨h0.lt_of_ne fun h => ?_, ?_, ?_, h3⟩
  · rw [← h] at h3; norm_num at h3
  · calc ∑ x, c x ^ 4 ≤ ∑ x, γ ^ 2 * c x ^ 2 := sum_le_sum fun x _ => by
          have : c x ^ 2 ≤ γ ^ 2 := sq_le_sq' (abs_le.1 (hc.le x)).1 (abs_le.1 (hc.le x)).2
          nlinarith [sq_nonneg (c x)]
      _ = γ ^ 2 := by rw [← mul_sum, hc.norm, mul_one]
  · calc ∑ x, |c x| ^ 3 ≤ ∑ x, γ * c x ^ 2 := sum_le_sum fun x _ => by
          rw [← sq_abs (c x)]; nlinarith [hc.le x, sq_nonneg |c x|]
      _ = γ := by rw [← mul_sum, hc.norm, mul_one]

lemma posPart (h : d ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) (h0 : 0 < ∑ x, c x ^ 2) :
    |E d (fun X => max (Last.lin c X) 0) - √(∑ x, c x ^ 2) * kap n d| ≤
      2 * ((√(∑ x, c x ^ 4) + (∑ x, c x ^ 2) / n) / √(∑ x, c x ^ 2) + (∑ x, |c x| ^ 3) / ∑ x, c x ^ 2) := by
  have := slice_posPart (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) hc h0
  rw [card_univ, Fintype.card_fin, Real.sqrt_mul' _ h0.le, vfac_eq] at this
  have e : √(∑ x, c x ^ 2) * kap n d = √(vf n d) * √(∑ x, c x ^ 2) * phi 0 := by unfold kap; ring
  rw [e]; exact this

lemma posPart_dir (h : d ≤ n) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) :
    |E d (fun X => max (Last.lin c X) 0) - kap n d| ≤ 6 * γ := by
  obtain ⟨g0, g4, g3, gn⟩ := hc.entries hγ
  have := posPart h hc.sum (by rw [hc.norm]; norm_num)
  rw [hc.norm, Real.sqrt_one, one_mul, div_one, div_one] at this
  refine this.trans ?_
  have h1 : √(∑ x, c x ^ 4) ≤ γ := Real.sqrt_le_iff.2 ⟨g0.le, g4⟩
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at gn; norm_num at gn
    · exact_mod_cast h
  have h2 : (1 : ℝ) / n ≤ γ := by rw [div_le_iff₀ hn]; nlinarith
  linarith

lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a + b)) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

lemma add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

lemma pert_four {c e : Fin n → ℝ} {s : ℝ} (g4 : ∑ x, c x ^ 4 ≤ (s ^ 2) ^ 2) (e2 : ∑ x, e x ^ 2 = 1) (e1 : ∀ x, |e x| ≤ 1) :
    ∑ x, (c x + s * e x) ^ 4 ≤ (4 * s ^ 2) ^ 2 := by
  have : ∀ x, (c x + s * e x) ^ 4 ≤ 8 * c x ^ 4 + 8 * (s ^ 2) ^ 2 * e x ^ 2 := fun x => by
    have b1 : e x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (e1 x)
    have b2 := add_pow_four_le (c x) (s * e x)
    have b4 : e x ^ 2 * e x ^ 2 ≤ e x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) b1
    have b5 : (s ^ 2) ^ 2 * (e x ^ 2 * e x ^ 2) ≤ (s ^ 2) ^ 2 * e x ^ 2 := by gcongr
    have b3 : (s * e x) ^ 4 = (s ^ 2) ^ 2 * (e x ^ 2 * e x ^ 2) := by ring
    linarith
  refine (sum_le_sum fun x _ => this x).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e2]; nlinarith

lemma pert_three {c e : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (g3 : ∑ x, |c x| ^ 3 ≤ s ^ 2) (e2 : ∑ x, e x ^ 2 = 1)
    (e1 : ∀ x, |e x| ≤ 1) : ∑ x, |c x + s * e x| ^ 3 ≤ 8 * s ^ 2 := by
  have : ∀ x, |c x + s * e x| ^ 3 ≤ 4 * |c x| ^ 3 + 4 * s ^ 2 * e x ^ 2 := fun x => by
    have b0 : |c x + s * e x| ≤ |c x| + s * |e x| := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hs])
    have b2 := add_pow_three_le (abs_nonneg (c x)) (show 0 ≤ s * |e x| by positivity)
    have b3 : (s * |e x|) ^ 3 ≤ s ^ 2 * e x ^ 2 := by
      have : (s * |e x|) ^ 3 = s ^ 2 * e x ^ 2 * (s * |e x|) := by rw [← sq_abs (e x)]; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hs1 (abs_nonneg _) (e1 x))
    have b4 := pow_le_pow_left₀ (abs_nonneg _) b0 3
    linarith
  refine (sum_le_sum fun x _ => this x).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e2]; linarith

lemma err_bound {γ N2 S4 S3 : ℝ} {n : ℕ} (g0 : 0 < γ) (n1 : 1 / 2 ≤ N2) (n2 : N2 ≤ 2) (n3 : 7 / 10 ≤ √N2) (n5 : (1 : ℝ) / n ≤ γ)
    (p4 : S4 ≤ (4 * γ) ^ 2) (p3 : S3 ≤ 8 * γ) : 2 * ((√S4 + N2 / n) / √N2 + S3 / N2) ≤ 50 * γ := by
  have b1 : √S4 ≤ 4 * γ := Real.sqrt_le_iff.2 ⟨by positivity, p4⟩
  have b2 : N2 / n ≤ 2 * γ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul n2 n5 (by positivity) (by norm_num)
  have r1 : (√S4 + N2 / n) / √N2 ≤ 9 * γ := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have r2 : S3 / N2 ≤ 16 * γ := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma sub_final {γ s κ q W G0 G1 N : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (g0 : 0 < γ) (h0 : κ - 6 * γ ≤ G0) (h1 : G1 ≤ N * κ + 50 * γ)
    (h2 : G0 + s * (W + κ * q) ≤ G1) (h3 : N ≤ 1 + s * q + γ / 2) : s * W ≤ 57 * γ := by
  have : N * κ ≤ (1 + s * q + γ / 2) * κ := by gcongr
  nlinarith

/-- the subgradient `E H_c(X) (1_X - p)` is close to `κ₁ c` -/
lemma cen_half (h0 : 0 < d) (h : d < n) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) :
    ∑ x, (cen d (half c) x - kap n d * c x) ^ 2 ≤ 3249 * γ := by
  obtain ⟨g0, g4, g3, gn⟩ := hc.entries hγ
  have hn2 : 2 ≤ n := by omega
  have hk0 := kap_pos h0 h
  have hk1 := kap_le h.le hn2
  set w : Fin n → ℝ := fun x => cen d (half c) x - kap n d * c x with hw
  set W := √(∑ x, w x ^ 2) with hW
  have hS : 0 ≤ ∑ x, w x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hWs : W ^ 2 = ∑ x, w x ^ 2 := Real.sq_sqrt hS
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hw0 : ∑ x, w x = 0 := by
    rw [hw, sum_sub_distrib, sum_cen _ (by omega), ← mul_sum, hc.sum]; ring
  suffices W ≤ 57 * √γ by
    rw [← hWs]; calc W ^ 2 ≤ (57 * √γ) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt g0.le]; norm_num
  have sγ := Real.sqrt_pos.2 g0
  have sqg := Real.sq_sqrt g0.le
  -- crude bound
  have crude : W ^ 2 ≤ 4 := by
    rw [hWs]
    have a1 := sum_cen_sq_le (d := d) (by omega) h.le hn2 (half c)
    have a2 : E d (fun X => half c X ^ 2) ≤ 1 := E_le h.le fun X _ => by have := half_mem c X; nlinarith
    have a3 := vf_le_one h.le hn2
    have a4 := vf_pos h0 h
    have a5 : ∑ x, w x ^ 2 ≤ 2 * ∑ x, cen d (half c) x ^ 2 + 2 * (kap n d ^ 2 * ∑ x, c x ^ 2) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => by simp only [hw]; nlinarith [sq_nonneg (cen d (half c) x + kap n d * c x)]
    rw [hc.norm] at a5
    have a6 := E_nonneg (d := d) (f := fun X => half c X ^ 2) fun X _ => sq_nonneg _
    nlinarith
  by_cases hsmall : 1 / 16 < γ
  · have : 1 / 4 ≤ √γ := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  push Not at hsmall
  rcases hW0.eq_or_lt with hz | hpos
  · rw [← hz]; positivity
  set e : Fin n → ℝ := fun x => w x / W with he
  have e2 : ∑ x, e x ^ 2 = 1 := by
    simp only [he, div_pow, ← sum_div]; rw [← hWs, div_self (by positivity)]
  have es : ∑ x, e x = 0 := by simp only [he, ← sum_div, hw0, zero_div]
  have e1 : ∀ x, |e x| ≤ 1 := fun x => by
    rw [← sq_le_one_iff_abs_le_one, ← e2]
    exact single_le_sum (f := fun x => e x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
  set q : ℝ := ∑ x, c x * e x with hq
  have hq1 : |q| ≤ 1 := by
    have a1 := sum_mul_le_norm univ c e
    have a2 := sum_mul_le_norm univ (fun x => -c x) e
    simp only [neg_mul, sum_neg_distrib, neg_sq] at a2
    rw [hc.norm, e2, Real.sqrt_one, one_mul] at a1 a2
    exact abs_le.2 ⟨by linarith, a1⟩
  set c' : Fin n → ℝ := fun x => c x + √γ * e x with hc'
  have s1 : ∑ x, c' x = 0 := by simp only [hc', sum_add_distrib, ← mul_sum, hc.sum, es]; ring
  have s2 : ∑ x, c' x ^ 2 = 1 + 2 * √γ * q + γ := by
    have : ∀ x, c' x ^ 2 = c x ^ 2 + 2 * √γ * (c x * e x) + γ * e x ^ 2 := fun x => by
      simp only [hc']; linear_combination e x ^ 2 * sqg
    simp only [this, sum_add_distrib, ← mul_sum, hc.norm, e2, ← hq, mul_one]
  have qa := abs_le.1 hq1
  have sγ4 : √γ ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  set N2 := ∑ x, c' x ^ 2 with hN2
  have n1 : 1 / 2 ≤ N2 := by rw [s2]; nlinarith
  have n2 : N2 ≤ 2 := by rw [s2]; nlinarith
  have n3 : 7 / 10 ≤ √N2 := Real.le_sqrt_of_sq_le (by linarith)
  have n4 : √N2 ≤ 1 + √γ * q + γ / 2 := Real.sqrt_le_iff.2 ⟨by nlinarith, by rw [s2]; nlinarith [sq_nonneg (√γ * q + γ / 2)]⟩
  have p4 : ∑ x, c' x ^ 4 ≤ (4 * γ) ^ 2 := by
    have := pert_four (s := √γ) (by rw [sqg]; exact g4) e2 e1
    rw [sqg] at this; exact this
  have p3 : ∑ x, |c' x| ^ 3 ≤ 8 * γ := by
    have := pert_three sγ.le (by linarith) (by rw [sqg]; exact g3) e2 e1
    rw [sqg] at this; exact this
  have P := posPart h.le s1 (by linarith : (0 : ℝ) < ∑ x, c' x ^ 2)
  rw [← hN2] at P
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n5 : (1 : ℝ) / n ≤ γ := by rw [div_le_iff₀ hn]; nlinarith
  have r1 := err_bound g0 n1 n2 n3 n5 p4 p3
  have P2 := (abs_le.1 P).2
  have P1 := (abs_le.1 (posPart_dir h.le hc hγ)).1
  -- convexity
  have conv : E d (fun X => max (Last.lin c X) 0) + √γ * ∑ x, e x * cen d (half c) x ≤ E d fun X => max (Last.lin c' X) 0 := by
    rw [inner_cen es, ← E_mul, ← E_add]
    refine E_mono fun X _ => ?_
    have := half_mul_le c c' X
    have hl : Last.lin c' X = Last.lin c X + √γ * Last.lin e X := by rw [hc', lin_add]
    rw [hl, mul_add, half_mul] at this
    rw [hl]; linarith only [this]
  have hwe : ∑ x, e x * cen d (half c) x = W + kap n d * q := by
    have b1 : ∑ x, e x * w x = W := by
      simp only [he]
      have : ∀ x, w x / W * w x = w x ^ 2 / W := fun x => by ring
      simp only [this, ← sum_div]; rw [← hWs, sq, mul_div_assoc, div_self hpos.ne', mul_one]
    have b2 : ∑ x, e x * w x = ∑ x, e x * cen d (half c) x - kap n d * q := by
      rw [hq, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by simp only [hw]; ring
    linarith
  rw [hwe] at conv
  have fin : √γ * W ≤ 57 * γ := by
    refine sub_final (G0 := E d fun X => max (Last.lin c X) 0) (G1 := E d fun X => max (Last.lin c' X) 0) hk0 hk1 g0 ?_ ?_ conv n4
    · linarith only [P1]
    · linarith only [P2, r1]
  have : √γ * W ≤ √γ * (57 * √γ) := by rw [show √γ * (57 * √γ) = 57 * (√γ ^ 2) by ring, sqg]; exact fin
  exact le_of_mul_le_mul_left this sγ

/-- `Pr(c(X) ≥ 0) = 1/2 + O(γ)` -/
lemma E_half (h0 : 0 < d) (h : d < n) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) :
    |E d (half c) - 1 / 2| ≤ 10 * γ / √((d : ℝ) / n * (1 - d / n)) := by
  have := slice_kolmogorov (M := (univ : Finset (Fin n))) (k := d) h0 (by simpa using h) (c := fun x => -c x)
    (by simp [hc.sum]) (by simpa using hc.norm) (γ := γ) (fun x _ => by simpa using hc.le x) 0
  rw [Phi_zero, card_univ, Fintype.card_fin] at this
  have e : E d (half c) = sprob univ d fun X => ∑ x ∈ X, -c x ≤ √(vfac (univ : Finset (Fin n)) d) * 0 := by
    unfold E sprob half
    refine smean_congr fun X _ _ => ?_
    congr 1; simp [Last.lin, sum_neg_distrib]
  rw [e]; exact this

end Locate
