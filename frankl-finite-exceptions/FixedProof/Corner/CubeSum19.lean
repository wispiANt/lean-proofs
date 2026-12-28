module

public import FixedProof.LargeT.Third
public import FixedProof.Corner.CubeTail
public import FixedProof.Corner.CubePairs

@[expose] public section

/-! Proposition 19, part (c): the numbers, and the combination of (a) and (b). -/
open Finset
namespace Corner.Cube
open LargeT Near

theorem sum_div_range (f : ℕ → ℝ) {q : ℕ} (hq : 0 < q) (N : ℕ) : ∑ j ∈ range (N * q), f (j / q) = q * ∑ l ∈ range N, f l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl (g := fun _ => f N) fun x hx => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (mem_range.mp hx), zero_add]]
    simp

/-- interpolation between the quadratic and the exponential bound -/
theorem inter {C W Δ g T E : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hg : 0 < Δ → Real.exp (3 / 50 * Real.log Δ) ≤ g)
    (h1 : E ≤ C * W * (Δ ^ 2 * Real.exp (11 / 25 * T))) (h2 : E ≤ C * W * Real.exp (-(14 / 25 * T))) :
    E ≤ C * W * g * (Δ * Real.exp (-(3 / 100 * T))) := by
  rcases hΔ.eq_or_lt with h | h
  · rw [← h] at h1 ⊢; simpa using h1
  have hCW : 0 ≤ C * W := mul_nonneg hC hW
  have e : Δ ^ 2 = Real.exp (2 * Real.log Δ) := by
    rw [show (2:ℝ) * Real.log Δ = ((2:ℕ):ℝ) * Real.log Δ by norm_num, Real.exp_nat_mul, Real.exp_log h]
  rw [e, ← Real.exp_add] at h1
  refine (mix (l := 53 / 100) hCW (by norm_num) (by norm_num) h1 h2).trans ?_
  rw [mul_assoc (C * W)]
  refine mul_le_mul_of_nonneg_left ?_ hCW
  calc _ = Real.exp (3 / 50 * Real.log Δ) * (Real.exp (Real.log Δ) * Real.exp (-(3 / 100 * T))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by rw [Real.exp_log h]; exact mul_le_mul_of_nonneg_right (hg h) (by positivity)

/-- the sum over all ranks above the cap -/
theorem sum_up {q l₀ : ℕ} (hq : 0 < q) {Δ : ℕ → ℝ} (hΔ : ∀ l, 0 ≤ Δ l) (anti : ∀ l ≤ l₀, Δ l₀ ≤ Δ l) {κ B : ℝ} (hκ : 0 < κ)
    (hl : 1 + 1 / κ ≤ B * (l₀ + 1)) (hB : 0 ≤ B) {E : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ j l, l ≤ l₀ → q * l ≤ j → E j ≤ X * (Δ l * Real.exp (-(κ * (j + 1 : ℕ))))) (d : ℕ) :
    ∑ j ∈ range d, E j ≤ X * ((q + B) * ∑ l ∈ range (l₀ + 1), Δ l) := by
  have ex : ∀ j : ℕ, Real.exp (-(κ * ((j + 1 : ℕ) : ℝ))) ≤ Real.exp (-(κ * j)) := fun j =>
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have ex1 : ∀ j : ℕ, Real.exp (-(κ * ((j + 1 : ℕ) : ℝ))) ≤ 1 := fun j => by
    rw [Real.exp_le_one_iff]; have : 0 ≤ κ * ((j + 1 : ℕ) : ℝ) := by positivity
    linarith
  have term : ∀ j, E j ≤ X * ((if j < (l₀ + 1) * q then Δ (j / q) else 0) + Δ l₀ * Real.exp (-(κ * j))) := fun j => by
    by_cases hj : j < (l₀ + 1) * q
    · rw [ite_eq_left hj]
      refine (h j (j / q) (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr hj)) (Nat.mul_div_le j q)).trans
        (mul_le_mul_of_nonneg_left ?_ hX)
      have := mul_le_of_le_one_right (hΔ (j / q)) (ex1 j)
      have := mul_nonneg (hΔ l₀) (Real.exp_pos (-(κ * j))).le
      linarith
    · rw [ite_eq_right hj, zero_add]
      refine (h j l₀ le_rfl ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ex j) (hΔ l₀)) hX)
      have : q * l₀ ≤ (l₀ + 1) * q := by rw [mul_comm]; exact Nat.mul_le_mul_right q (Nat.le_succ _)
      omega
  refine (sum_le_sum fun j _ => term j).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hX
  have a1 : ∑ j ∈ range d, (if j < (l₀ + 1) * q then Δ (j / q) else 0) ≤ q * ∑ l ∈ range (l₀ + 1), Δ l := by
    rw [← sum_div_range Δ hq, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_filter.mp hj).2) fun j _ _ => hΔ _
  have a2 : Δ l₀ * (l₀ + 1) ≤ ∑ l ∈ range (l₀ + 1), Δ l := by
    have := card_nsmul_le_sum (range (l₀ + 1)) Δ (Δ l₀) fun l hl => anti l (Nat.lt_succ_iff.mp (mem_range.mp hl))
    rw [card_range, nsmul_eq_mul] at this; push_cast at this; linarith
  have a3 : Δ l₀ * ∑ j ∈ range d, Real.exp (-(κ * j)) ≤ B * ∑ l ∈ range (l₀ + 1), Δ l := by
    calc _ ≤ Δ l₀ * (B * (l₀ + 1)) := mul_le_mul_of_nonneg_left ((geom_le hκ _).trans hl) (hΔ _)
      _ = B * (Δ l₀ * (l₀ + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 hB
  linarith

/-- the arithmetic mean is at least the geometric mean, in the form needed here -/
theorem sum_ge_of_prod {r : ℕ} (hr : 0 < r) {X : Fin r → ℕ} {B : ℕ} (h : B ^ r ≤ ∏ i, X i) : r * B ≤ ∑ i, X i := by
  by_contra hcon
  push Not at hcon
  have B0 : 0 < B := by
    by_contra h0
    rw [show B = 0 by omega] at hcon; simp at hcon
  have b0 : (0:ℝ) < B := by exact_mod_cast B0
  have h1 : ∏ i, ((X i : ℝ) / B) ≤ Real.exp (∑ i, ((X i : ℝ) / B - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := Real.add_one_le_exp ((X i : ℝ) / B - 1); linarith
  have h2 : ∑ i, ((X i : ℝ) / B - 1) < 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_neg, div_lt_iff₀ b0]
    exact_mod_cast hcon
  have h3 : (1:ℝ) ≤ ∏ i, ((X i : ℝ) / B) := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h
  have := Real.exp_lt_exp.mpr h2
  rw [Real.exp_zero] at this
  linarith

variable {r n t d m K : ℕ}

theorem Near.mid {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 256 * r ≤ A)
    {l : ℕ} (hl : l * h ≤ 1) : K + (r - 1) * l + 1 ≤ d ∧ (0:ℝ) < (layer n d m (K + (r - 1) * l)).card := by
  obtain ⟨r3, hr, -, h3, -, -, -, y1, q0, q3, x2, y2⟩ := P.basic he
  obtain ⟨m0, hmm, -, hdN, -⟩ := P.sizes he (by linarith)
  have h0 := P.h0
  have mn := P.mn
  have r0 : (0:ℝ) < r := by linarith
  have mm := P.mm; have a1 := P.a1; have xm := P.xm; have ym := P.ym
  have h5 : 10000 * h ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
  have il : (r - 1 : ℝ) * l + 1 ≤ h * m / 64 := by
    have h4 : (l:ℝ) ≤ 1 / h := (le_div_iff₀ h0).mpr hl
    have h5 : (r:ℝ) / h ≤ h * m / 256 := by
      rw [div_le_div_iff₀ h0 (by norm_num)]; linarith
    have h6 : (r:ℝ) * l ≤ r * (1 / h) := mul_le_mul_of_nonneg_left h4 r0.le
    have h7 : (r:ℝ) * (1 / h) = r / h := by ring
    have h8 : 1 ≤ (r:ℝ) / h := by rw [le_div_iff₀ h0]; linarith
    have : (0:ℝ) ≤ l := by positivity
    linarith
  have Kr : ((K + (r - 1) * l + 1 : ℕ) : ℝ) = K + ((r - 1) * l + 1) := by
    have := P.r3; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  have N0 : (0:ℝ) < n - m := by linarith
  have b1 : K + (r - 1) * l + 1 ≤ d := by
    have : ((K + (r - 1) * l + 1 : ℕ) : ℝ) ≤ d := by
      rw [Kr]
      have := mul_le_mul_of_nonneg_right (show 10000 * h ≤ y by linarith) N0.le
      have := mul_le_mul_of_nonneg_left mm h0.le
      have : 0 < h * (n - m) := by positivity
      linarith
    exact_mod_cast this
  have b2 : K + (r - 1) * l + 1 ≤ m := by
    have : ((K + (r - 1) * l + 1 : ℕ) : ℝ) ≤ m := by
      rw [Kr, ← xm]
      have := mul_le_mul_of_nonneg_right (show x + h / 64 ≤ 1 by linarith) m0.le
      linarith
    exact_mod_cast this
  refine ⟨b1, ?_⟩
  rw [card_layer mn.le (by omega)]
  have := Nat.choose_pos (show K + (r - 1) * l ≤ m by omega)
  have := Nat.choose_pos (show d - (K + (r - 1) * l) ≤ n - m by omega)
  positivity

/-- (a) for every rank above `K + (r-1) l` -/
theorem pairs_all {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 256 * r ≤ A)
    {l : ℕ} (hl : l * h ≤ 1) {D : Fin r → Finset (Finset ℕ)} (hF : Rows n t d D) (hO : ∀ i, Out n m (D i)) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hδ : ∀ i, (((layer n d m (K-l)).filter fun A => A ∉ D i).card : ℝ) ≤ δ * (layer n d m (K-l)).card) (i : Fin r)
    {j : ℕ} (hj : (r - 1) * l ≤ j) :
    (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ) ≤ (2 * (r - 1)) ^ 4 * δ ^ 2 * (layer n d m (K+(j+1))).card := by
  obtain ⟨b1, b2⟩ := P.mid he hA hl
  obtain ⟨-, -, -, hdN, -⟩ := P.sizes he (by have : (3:ℝ) ≤ r := (P.basic he).1
                                             linarith)
  have h1 := pairs P he hA hl hF δ0 hδ i
  rw [← add_assoc] at h1
  have := share_all P.mn.le b1 (by omega) (hO i) h1 b2 (j - (r - 1) * l)
  rwa [show K + (r - 1) * l + (j - (r - 1) * l + 1) = K + (j + 1) by omega] at this

/-- the missing shares decrease with the distance below the cap -/
theorem miss_mono {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 1 ≤ A)
    {l : ℕ} (hl : ((l + 1 : ℕ) : ℝ) * h ≤ 1) {F : Finset (Finset ℕ)} (hO : Out n m F) (h0 : ∀ l : ℕ, l * h ≤ 1 → (0:ℝ) < (layer n d m (K-l)).card) :
    (((layer n d m (K-(l+1))).filter fun A => A ∉ F).card : ℝ) / (layer n d m (K-(l+1))).card ≤
      ((layer n d m (K-l)).filter fun A => A ∉ F).card / (layer n d m (K-l)).card := by
  have hl' : (l:ℝ) * h ≤ 1 := by have := P.h0; push_cast at hl; linarith
  obtain ⟨b1, b2, -⟩ := P.low_layers he hA hl
  obtain ⟨b3, b4, -⟩ := P.low_layers he hA hl'
  have p1 := h0 _ hl
  have p2 := h0 _ hl'
  have Kd := P.Kd
  have hKm : K ≤ m := by rw [P.mK]; have := P.r3; nlinarith
  obtain ⟨k, hk⟩ : ∃ k, K = k + (l + 1) := ⟨K - (l + 1), by omega⟩
  rw [show K - l = k + 1 by omega] at p2 b4 ⊢
  rw [show K - (l + 1) = k by omega] at p1 ⊢
  have h1 := share_mono (F := F) P.mn.le (show k + 1 ≤ d by omega) (show k ≤ m by omega) b4 hO p1
  have s : ∀ k, (((layer n d m k).filter fun A => A ∈ F).card : ℝ) + ((layer n d m k).filter fun A => A ∉ F).card = (layer n d m k).card :=
    fun k => by exact_mod_cast card_filter_add_card_filter_not (s := layer n d m k) (fun A => A ∈ F)
  rw [div_le_div_iff₀ p1 p2]
  have s1 := s k; have s2 := s (k + 1)
  rw [← eq_sub_iff_add_eq] at s1 s2
  rw [s1, s2] at h1
  linarith

end Corner.Cube
