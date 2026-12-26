module

public import MCycles.Scaled

@[expose] public section

/-!
# The diagonal of a power of `W`

`(W ^ a) v v = 1 / n + (B ^ a) v v + (p v) / n` where `p` has squared norm and sum `O(n X)`.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

/-- A family of vectors. -/
abbrev Fam := ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ

/-- Squared norm and sum are `O(n X)`. -/
def Sm (p : Fam) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A →
  1 ≤ n → ns (p n A) ≤ C * (n * xX A) ∧ |∑ v, p n A v| ≤ C * (n * xX A)

theorem Sm.zero : Sm (fun _ _ _ => 0) := ⟨0, le_rfl, fun n A hA hn => by simp [ns]⟩

theorem Sm.add {p q : Fam} (hp : Sm p) (hq : Sm q) : Sm (fun n A v => p n A v + q n A v) := by
  obtain ⟨C, C0, hC⟩ := hp
  obtain ⟨D, D0, hD⟩ := hq
  refine ⟨2 * C + 2 * D, by positivity, fun n A hA hn => ?_⟩
  obtain ⟨a1, a2⟩ := hC n A hA hn
  obtain ⟨b1, b2⟩ := hD n A hA hn
  have x0 : 0 ≤ n * xX A := mul_nonneg (npos hA hn).le (xX_nonneg hA hn)
  constructor
  · have := ns_add (p n A) (q n A)
    have e : ns (fun v => p n A v + q n A v) = ns (p n A + q n A) := rfl
    rw [e]; nlinarith
  · rw [sum_add_distrib]
    have := abs_add_le (∑ v, p n A v) (∑ v, q n A v)
    nlinarith [mul_nonneg C0 x0, mul_nonneg D0 x0]

theorem Sm.sum {ι : Type*} (s : Finset ι) (p : ι → Fam) (h : ∀ i ∈ s, Sm (p i)) :
    Sm (fun n A v => ∑ i ∈ s, p i n A v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sm.zero
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using this

theorem pow_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n) (c : ℕ)
    (i j : Fin n) : (bB A ^ c) j i = (-1) ^ c * (bB A ^ c) i j := by
  have : (bB A ^ c)ᵀ = (-1 : ℝ) ^ c • bB A ^ c := by
    rw [transpose_pow, bB_tr hA hn, neg_eq_neg_one_mul]
    have : (-1 : Matrix (Fin n) (Fin n) ℝ) * bB A = (-1 : ℝ) • bB A := by simp
    rw [this, smul_pow]
  exact congrFun (congrFun this i) j

theorem col_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n) (c : ℕ)
    (v : Fin n) : ∑ u, (bB A ^ c) u v = (-1) ^ c * bv A c v := by
  simp only [bv, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, mul_sum]
  exact sum_congr rfl fun u _ => pow_skew hA hn c v u

/-- Telescoping. -/
theorem pow_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n) (a : ℕ)
    (u v : Fin n) : (wW A ^ (a + 1)) u v = (bB A ^ (a + 1)) u v +
      (∑ i ∈ range (a + 1), wv A i u * ((-1) ^ (a - i) * bv A (a - i) v)) / n := by
  have n0 := npos hA hn
  have key : ∀ a (u v : Fin n), (wW A ^ (a + 1)) u v = (bB A ^ (a + 1)) u v +
      (∑ i ∈ range (a + 1), wv A i u * ∑ w, (bB A ^ (a - i)) w v) / n := by
    intro a
    induction a with
    | zero =>
      intro u v
      simp [wv_zero, wW, bB, Matrix.one_apply, add_div]; ring
    | succ a ih =>
      intro u v
      have s : ∀ M : Matrix (Fin n) (Fin n) ℝ, (M * wW A) u v =
          (∑ w, M u w) / n + ∑ w, M u w * bB A w v := by
        intro M
        simp only [Matrix.mul_apply, wW, bB, sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [pow_succ, s]
      have h1 : ∑ w, (wW A ^ (a + 1)) u w = wv A (a + 1) u := by
        simp [wv, Matrix.mulVec, dotProduct]
      rw [h1]
      simp only [ih, add_mul, sum_add_distrib]
      rw [sum_range_succ _ (a + 1), pow_succ (bB A) (a + 1), Matrix.mul_apply]
      have h2 : ∑ w, (∑ i ∈ range (a + 1), wv A i u * ∑ x, (bB A ^ (a - i)) x w) / n * bB A w v =
          (∑ i ∈ range (a + 1), wv A i u * ∑ x, (bB A ^ (a + 1 - i)) x v) / n := by
        simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        rw [show a + 1 - i = (a - i) + 1 by omega, pow_succ]
        simp only [Matrix.mul_apply]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul]; ring
      rw [h2]
      simp only [Nat.sub_self, pow_zero, Matrix.one_apply, sum_ite_eq', mem_univ, ite_true]
      ring
  rw [key]
  simp only [col_sum hA hn]

/-- **The diagonal of a power of `W`.** -/
theorem diag_W (a : ℕ) : ∃ p : Fam, Sm p ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A →
    1 ≤ n → ∀ v, (wW A ^ (a + 1)) v v = 1 / n + (bB A ^ (a + 1)) v v + p n A v / n := by
  obtain ⟨C, C0, hC⟩ := wv_close a
  have sm0 : Sm (fun n A v => wv A a v - 1) :=
    ⟨C, C0, fun n A hA hn => ⟨(hC n A hA hn).1, (hC n A hA hn).2.2⟩⟩
  have sm1 := Sm.sum (range a) (fun i => fun n A v =>
      wv A i v * ((-1) ^ (a - i) * bv A (a - i) v)) (fun i hi => by
    have hi' := mem_range.mp hi
    obtain ⟨c, hc⟩ : ∃ c, a - i = c + 1 := ⟨a - i - 1, by omega⟩
    rw [hc]
    obtain ⟨D, D0, hD⟩ := wv_close i
    refine ⟨(D + 1) ^ 2 + D + 3, by positivity, fun n A hA hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hD n A hA hn
    have x0 : 0 ≤ n * xX A := mul_nonneg (npos hA hn).le (xX_nonneg hA hn)
    have b := ns_bv hA hn c
    have sq1 : ((-1 : ℝ) ^ (c + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have ab1 : |(-1 : ℝ) ^ (c + 1)| = 1 := by simp
    constructor
    · have : ns (fun v => wv A i v * ((-1) ^ (c + 1) * bv A (c + 1) v)) ≤
          (D + 1) ^ 2 * ns (bv A (c + 1)) := by
        simp only [ns, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [mul_pow, mul_pow, sq1, one_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h := h2 v
        rw [Pi.sub_apply, Pi.one_apply, abs_le] at h
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [h.1, h.2]
      nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg (D + 1)), mul_nonneg D0 x0]
    · have e : ∑ v, wv A i v * ((-1) ^ (c + 1) * bv A (c + 1) v) =
          (-1) ^ (c + 1) * (∑ v, (wv A i - 1) v * bv A (c + 1) v + ∑ v, bv A (c + 1) v) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [Pi.sub_apply, Pi.one_apply]; ring
      rw [e, abs_mul, ab1, one_mul]
      have t1 := abs_add_le (∑ v, (wv A i - 1) v * bv A (c + 1) v) (∑ v, bv A (c + 1) v)
      have t2 := dot_le (wv A i - 1) (bv A (c + 1))
      have t3 := sum_bv hA hn c
      nlinarith [mul_nonneg (sq_nonneg (D + 1)) x0])
  refine ⟨_, sm1.add sm0, fun n A hA hn v => ?_⟩
  have n0 := npos hA hn
  rw [pow_sub hA hn, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_mul, bv_zero, Pi.one_apply, mul_one]
  field_simp
  ring

end SavchenkoEight
