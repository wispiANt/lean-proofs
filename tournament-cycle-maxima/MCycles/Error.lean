module

public import MCycles.Good
public import MCycles.Diag
public import MCycles.Expand

@[expose] public section

/-!
# The part with loss one, up to small errors

`Er f`: for every `δ > 0` and `n` large in terms of `δ`, `f ≤ δ (X + Y / n)`.
The rank-one corrections in the diagonals of the powers of `W` contribute such an error.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

def Er (f : Fn) : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n, N ≤ n → 1 ≤ n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, IsSgn A → f n A ≤ δ * (xX A + 1 / n * yY A)

namespace Er
variable {f g : Fn}

theorem mono (hg : Er g) (h : ∀ n A, 1 ≤ n → IsSgn A → f n A ≤ g n A) : Er f := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hg δ hδ
  exact ⟨N, fun n h1 hn A hA => (h n A hn hA).trans (hN n h1 hn A hA)⟩

theorem zero : Er (fun _ _ => 0) := by
  intro δ hδ
  refine ⟨0, fun n _ hn A hA => ?_⟩
  have := xX_nonneg hA hn
  have := yY_nonneg hA hn
  positivity

theorem add (hf : Er f) (hg : Er g) : Er (fun n A => f n A + g n A) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hf (δ / 2) (by linarith)
  obtain ⟨M, hM⟩ := hg (δ / 2) (by linarith)
  refine ⟨max N M, fun n h1 hn A hA => ?_⟩
  have a := hN n (le_of_max_le_left h1) hn A hA
  have b := hM n (le_of_max_le_right h1) hn A hA
  simp only
  linarith

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Fn) (h : ∀ i ∈ s, Er (f i)) :
    Er (fun n A => ∑ i ∈ s, f i n A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Er.zero
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using this

theorem smul (c : ℝ) (hc : 0 ≤ c) (hf : Er f) : Er (fun n A => c * f n A) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hf (δ / (c + 1)) (by positivity)
  refine ⟨N, fun n h1 hn A hA => ?_⟩
  have a := hN n h1 hn A hA
  have x0 := xX_nonneg hA hn
  have y0 := yY_nonneg hA hn
  have b : 0 ≤ δ / (c + 1) * (xX A + 1 / n * yY A) := by positivity
  calc c * f n A ≤ c * (δ / (c + 1) * (xX A + 1 / n * yY A)) := mul_le_mul_of_nonneg_left a hc
    _ ≤ (c + 1) * (δ / (c + 1) * (xX A + 1 / n * yY A)) := by gcongr; linarith
    _ = _ := by field_simp

/-- `X / n` is small, and so is `Y / n ^ 2`. -/
theorem lead (C : ℝ) (hC : 0 ≤ C) : Er (fun n A => C * (1 / n * (xX A + 1 / n * yY A))) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
  refine ⟨N, fun n h1 hn A hA => ?_⟩
  have n0 := npos hA hn
  have x0 := xX_nonneg hA hn
  have y0 := yY_nonneg hA hn
  have : C ≤ δ * n := by
    rw [div_le_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith
  have b : 0 ≤ xX A + 1 / n * yY A := by positivity
  have c : C * (1 / n) ≤ δ := by rw [mul_one_div, div_le_iff₀ n0]; exact this
  calc _ = C * (1 / n) * (xX A + 1 / n * yY A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c b
end Er

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem sig_cases (hA : IsSgn A) (hn : 1 ≤ n) : xX A = 0 ∨ (1 / (n : ℝ)) ^ 3 ≤ xX A := by
  have n0 := npos hA hn
  obtain ⟨z, hz⟩ := hA.sig_int
  rcases Nat.eq_zero_or_pos z with h | h
  · left; rw [xX, hz, h]; simp
  · right
    rw [xX, hz, one_div, inv_pow, ← one_div]
    have : (1 : ℝ) ≤ z := by exact_mod_cast h
    gcongr

theorem pow_diag_le (hA : IsSgn A) (hn : 1 ≤ n) (j : ℕ) (v : Fin n) :
    0 ≤ (pP A ^ (j + 2)) v v ∧ (pP A ^ (j + 2)) v v ≤ 3 * (1 / n) ^ 2 + 2 * fv A v := by
  refine ⟨?_, le_trans ?_ (pP_sq_le hA hn v)⟩
  all_goals obtain ⟨z, u, o, hz, hu, -, -, hd, -⟩ := spec hA hn; rw [hd]
  · exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hz i).1 _) (hu i v)
  · rw [hd]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hu i v)
    exact pow_le_pow_of_le_one (hz i).1 (by linarith [(hz i).2]) (by omega)

/-- Diagonals of powers of `B` are constant up to `O(t ^ 2 + f)`. -/
theorem diag_B (hA : IsSgn A) (hn : 1 ≤ n) (c : ℕ) (hc : 1 ≤ c) : ∃ β : ℝ, |β| ≤ 1 / n ∧
    ∀ v, |(bB A ^ c) v v - β| ≤ 3 * (1 / n) ^ 2 + 2 * fv A v := by
  have t0 := tpos hA hn
  have t1 := tle hA hn
  have nn : ∀ v, 0 ≤ 3 * (1 / (n : ℝ)) ^ 2 + 2 * fv A v := fun v => by
    have := fv_nonneg (A := A) v; positivity
  rcases Nat.even_or_odd' c with ⟨j, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    cases j with
    | zero =>
      refine ⟨-(1 / n - (1 / n) ^ 2), ?_, fun v => ?_⟩
      · rw [abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
      · rw [bB_even hA hn]
        have : (-1 : ℝ) ^ (0 + 1) * (pP A ^ (0 + 1)) v v - -(1 / (n : ℝ) - (1 / n) ^ 2) = 0 := by
          rw [zero_add, pow_one, pow_one, pP_diag hA hn]; ring
        rw [this, abs_zero]; exact nn v
    | succ j =>
      refine ⟨0, by rw [abs_zero]; exact t0.le, fun v => ?_⟩
      obtain ⟨a, b⟩ := pow_diag_le hA hn j v
      rw [sub_zero, bB_even hA hn, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg a]
      exact b
  · refine ⟨0, by rw [abs_zero]; exact t0.le, fun v => ?_⟩
    rw [bB_odd hA hn _ (by simp), sub_zero, abs_zero]; exact nn v

theorem sq_young (x y L : ℝ) (hL : 0 < L) : x * y ≤ L * x ^ 2 + y ^ 2 / L := by
  have : 0 ≤ (L * x - y) ^ 2 / L := by positivity
  have e : (L * x - y) ^ 2 / L = L * x ^ 2 - 2 * (x * y) + y ^ 2 / L := by field_simp; ring
  rw [e] at this
  have a : 0 ≤ L * x ^ 2 := by positivity
  have b : 0 ≤ y ^ 2 / L := by positivity
  linarith

/-- The linear correction term is small. -/
theorem corr_one {p : Fam} (hp : Sm p) (c : ℕ) (hc : 1 ≤ c) :
    Er (fun n A => |∑ v, 1 / (n : ℝ) * p n A v * (1 / n + (bB A ^ c) v v)|) := by
  obtain ⟨C, C0, hC⟩ := hp
  intro δ hδ
  set L : ℝ := 40 / δ with hL
  have L0 : 0 < L := by positivity
  obtain ⟨N, hN⟩ := Er.lead (2 * C + 2 * (L * C)) (by positivity) (δ / 2) (by linarith)
  refine ⟨N, fun n h1 hn A hA => ?_⟩
  have err := hN n h1 hn A hA
  obtain ⟨a1, a2⟩ := hC n A hA hn
  have n0 := npos hA hn
  have t0 := tpos hA hn
  have t1 := tle hA hn
  have x0 := xX_nonneg hA hn
  have y0 := yY_nonneg hA hn
  obtain ⟨β, hβ, hb⟩ := diag_B hA hn c hc
  simp only at err ⊢
  have nt : (n : ℝ) * (1 / n) = 1 := by field_simp
  rcases sig_cases hA hn with X0 | X0
  · have ns0 : ns (p n A) = 0 := le_antisymm (by rw [X0] at a1; linarith) (ns_nonneg _)
    have : ∀ v, p n A v = 0 := fun v => by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p n A j))).mp ns0 v (mem_univ v)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [this]
    simp; positivity
  set t := 1 / (n : ℝ) with ht
  have split : ∑ v, t * p n A v * (t + (bB A ^ c) v v) =
      t * (t + β) * ∑ v, p n A v + ∑ v, t * p n A v * ((bB A ^ c) v v - β) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have p1 : |t * (t + β) * ∑ v, p n A v| ≤ 2 * C * (t * xX A) := by
    rw [abs_mul, abs_mul, abs_of_pos t0]
    have : |t + β| ≤ 2 * t := (abs_add_le _ _).trans (by rw [abs_of_pos t0]; linarith)
    calc t * |t + β| * |∑ v, p n A v| ≤ t * (2 * t) * (C * (n * xX A)) := by gcongr
      _ = 2 * C * (t * xX A) * (n * t) := by ring
      _ = _ := by rw [nt, mul_one]
  have p2 : |∑ v, t * p n A v * ((bB A ^ c) v v - β)| ≤
      2 * (L * C) * (t * xX A) + 9 * xX A / L + 4 * (t * yY A) / L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ v, |t * p n A v * ((bB A ^ c) v v - β)| ≤
        2 * (L * (t ^ 2 * p n A v ^ 2)) + 9 * t ^ 4 / L + 4 * (t * fv A v) / L := by
      intro v
      rw [abs_mul, abs_mul, abs_of_pos t0]
      have f0 := fv_nonneg (A := A) v
      have f1 := fv_le hA hn v
      have h1 : t * |p n A v| * |(bB A ^ c) v v - β| ≤
          t * |p n A v| * (3 * t ^ 2 + 2 * fv A v) :=
        mul_le_mul_of_nonneg_left (hb v) (by positivity)
      have h2 := sq_young (t * |p n A v|) (3 * t ^ 2) L L0
      have h3 := sq_young (t * |p n A v|) (2 * fv A v) L L0
      have h4 : (2 * fv A v) ^ 2 / L ≤ 4 * (t * fv A v) / L := by gcongr; nlinarith
      rw [mul_pow, sq_abs] at h2 h3
      have h5 : (3 * t ^ 2) ^ 2 / L = 9 * t ^ 4 / L := by ring
      rw [h5] at h2
      linarith
    refine (sum_le_sum fun v _ => pt v).trans ?_
    simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_fv, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have q1 : t ^ 2 * ∑ v, p n A v ^ 2 ≤ C * (t * xX A) := by
      calc t ^ 2 * ∑ v, p n A v ^ 2 ≤ t ^ 2 * (C * (n * xX A)) := by gcongr; exact a1
        _ = C * (t * xX A) * (n * t) := by ring
        _ = _ := by rw [nt, mul_one]
    have q2 : (n : ℝ) * (9 * t ^ 4 / L) ≤ 9 * xX A / L := by
      have : (n : ℝ) * (9 * t ^ 4 / L) = 9 * t ^ 3 / L * (n * t) := by ring
      rw [this, nt, mul_one]; gcongr
    have q3 := mul_le_mul_of_nonneg_left q1 L0.le
    have q4 : 9 * ((n : ℝ) * t ^ 4) / L = n * (9 * t ^ 4 / L) := by ring
    linarith
  have r1 : 9 * xX A / L ≤ δ / 4 * xX A := by rw [hL]; field_simp; linarith
  have r2 : 4 * (t * yY A) / L ≤ δ / 4 * (t * yY A) := by
    have : 0 ≤ t * yY A := by positivity
    rw [hL]; field_simp; nlinarith
  have r3 : 0 ≤ t * (t * yY A) := by positivity
  have r4 : 0 ≤ (2 * C + 2 * (L * C)) * (t * (t * yY A)) := by positivity
  have r5 : 0 ≤ t * yY A := by positivity
  have r6 : 0 ≤ δ * (t * yY A) := by positivity
  have r7 : 0 ≤ δ * xX A := by positivity
  linarith

/-- The quadratic correction term is small. -/
theorem corr_two {p q : Fam} (hp : Sm p) (hq : Sm q) :
    Er (fun n A => |∑ v, (1 / (n : ℝ) * p n A v) * (1 / n * q n A v)|) := by
  obtain ⟨C, C0, hC⟩ := hp
  obtain ⟨D, D0, hD⟩ := hq
  refine (Er.lead (C + D) (by positivity)).mono fun n A hn hA => ?_
  have a := (hC n A hA hn).1
  have b := (hD n A hA hn).1
  have t0 := tpos hA hn
  have n0 := npos hA hn
  have x0 := xX_nonneg hA hn
  have y0 := yY_nonneg hA hn
  have e : ∑ v, (1 / (n : ℝ) * p n A v) * (1 / n * q n A v) =
      (1 / n) ^ 2 * ∑ v, p n A v * q n A v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have nt : (n : ℝ) * (1 / n) = 1 := by field_simp
  calc (1 / (n : ℝ)) ^ 2 * |∑ v, p n A v * q n A v|
      ≤ (1 / n) ^ 2 * (C * (n * xX A) + D * (n * xX A)) := by
        gcongr; exact (dot_le _ _).trans (add_le_add a b)
    _ = (C + D) * (1 / n * xX A) * (n * (1 / n)) := by ring
    _ = (C + D) * (1 / n * xX A) := by rw [nt, mul_one]
    _ ≤ _ := by gcongr; linarith [mul_nonneg t0.le y0]

/-- The trace and the part with loss one, scaled. -/
noncomputable def phi (k : ℕ) : Fn := fun n A => (wW A ^ (k + 1)).trace -
  (k + 1) / 2 * ∑ a ∈ range k, ∑ v, (wW A ^ (a + 1)) v v * (wW A ^ (k - a)) v v
noncomputable def phi0 (k : ℕ) : Fn := fun n A => (wW A ^ (k + 1)).trace -
  (k + 1) / 2 * ∑ a ∈ range k, ∑ v, (1 / n + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (k - a)) v v)

theorem phi_sub (k : ℕ) : Er (fun n A => phi k n A - phi0 k n A) := by
  have main : ∀ a ∈ range k, Er (fun n A =>
      |∑ v, (wW A ^ (a + 1)) v v * (wW A ^ (k - a)) v v -
        ∑ v, (1 / n + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (k - a)) v v)|) := by
    intro a ha
    have ha' := mem_range.mp ha
    obtain ⟨b, hb⟩ : ∃ b, k - a = b + 1 := ⟨k - a - 1, by omega⟩
    rw [hb]
    obtain ⟨p, sp, hp⟩ := diag_W a
    obtain ⟨q, sq, hq⟩ := diag_W b
    refine (((corr_one sp (b + 1) (by omega)).add (corr_one sq (a + 1) (by omega))).add
      (corr_two sp sq)).mono fun n A hn hA => ?_
    have e : ∑ v, (wW A ^ (a + 1)) v v * (wW A ^ (b + 1)) v v -
        ∑ v, (1 / n + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (b + 1)) v v) =
        ∑ v, 1 / (n : ℝ) * p n A v * (1 / n + (bB A ^ (b + 1)) v v) +
        ∑ v, 1 / (n : ℝ) * q n A v * (1 / n + (bB A ^ (a + 1)) v v) +
        ∑ v, (1 / (n : ℝ) * p n A v) * (1 / n * q n A v) := by
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [hp n A hA hn v, hq n A hA hn v]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine ((Er.sum _ _ main).smul (((k : ℝ) + 1) / 2) (by positivity)).mono fun n A hn hA => ?_
  have h1 := abs_sum_le_sum_abs (fun a => ∑ v, (wW A ^ (a + 1)) v v * (wW A ^ (k - a)) v v -
        ∑ v, (1 / (n : ℝ) + (bB A ^ (a + 1)) v v) * (1 / n + (bB A ^ (k - a)) v v)) (range k)
  rw [sum_sub_distrib] at h1
  have h2 := (neg_abs_le _).trans' (neg_le_neg h1)
  have h3 : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  simp only [phi, phi0]
  linarith

/-- For regular tournaments there is no correction. -/
theorem phi_reg (k : ℕ) (hA : IsSgn A) (hn : 1 ≤ n) (h : xX A = 0) : phi k n A = phi0 k n A := by
  have d : ∀ a v, (wW A ^ (a + 1)) v v = 1 / n + (bB A ^ (a + 1)) v v := by
    intro a v
    obtain ⟨p, ⟨C, -, hC⟩, hp⟩ := diag_W a
    have a1 := (hC n A hA hn).1
    rw [h, mul_zero, mul_zero] at a1
    have ns0 : ns (p n A) = 0 := le_antisymm a1 (ns_nonneg _)
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p n A j))).mp ns0 v (mem_univ v)
    rw [hp n A hA hn v, pow_eq_zero_iff (two_ne_zero) |>.mp this]; ring
  simp only [phi, phi0]
  congr 2
  refine sum_congr rfl fun a ha => sum_congr rfl fun v _ => ?_
  have ha' := mem_range.mp ha
  obtain ⟨b, hb⟩ : ∃ b, k - a = b + 1 := ⟨k - a - 1, by omega⟩
  rw [hb, d, d]

end SavchenkoEight
