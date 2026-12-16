module

public import Gram.Strings
public import Gram.Unsigned

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram.Strings.Unsigned
open Transfer
variable {n m h : ℕ}

def c (r : ℕ) : ℝ := if r = 1 then 4 else 1 + (r : ℝ)⁻¹
def u (n m h k : ℕ) := (n : ℝ) * edge n m h k / ((n-k : ℕ) * c (n-k))
def α (r : ℕ) (s : ℝ) := √(√s / √(√r))
def β (r : ℕ) (s : ℝ) := √(√s * √(√r))
def frame (r : ℕ) (i j : Fin n) : ℝ :=
  if r = 1 then (if i = j then 1 else 0)
  else ((if i = j then 1 else 0) - (r : ℝ)⁻¹) / √(1 - (r : ℝ)⁻¹)
def p (n m h k : ℕ) := α (n-k) (u n m h k)
def q (n m h k : ℕ) (i j : Fin n) := β (n-k) (u n m h k) * frame (n-k) i j
def A (n m h : ℕ) := family m (p n m h) (q n m h)

theorem psd (i : Fin n) : (A n m h i).PosSemidef := positive _ _ _

def diagFrame (r : ℕ) := if r = 1 then (1 : ℝ) else √(1 - (r : ℝ)⁻¹)
lemma off {r : ℕ} (hr : 1 < r) : 0 < 1 - (r : ℝ)⁻¹ := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hr))

lemma frame_self {r : ℕ} (hr : 0 < r) (i : Fin n) : frame r i i = diagFrame r := by
  unfold frame diagFrame
  simp only [ite_true]
  split
  · rfl
  next he =>
    have h := off (show 1 < r by omega)
    rw [div_eq_iff (sqrt_pos.mpr h).ne', mul_self_sqrt h.le]

lemma coefficient {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    (β r s * α r s)^2 = s := by
  unfold β α
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have he : 0 < √(√r) := by positivity
  field_simp
  exact sq_sqrt hs

lemma cpos (r : ℕ) : 0 < c r := by unfold c; split <;> positivity

lemma diagonal_cost {r : ℕ} (hr : 0 < r) :
    ((r : ℝ)/(r+1 : ℝ))^3 ≤ diagFrame r ^ 2 / c r := by
  by_cases he : r = 1
  · subst r; norm_num [diagFrame, c]
  have hh : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  simp only [diagFrame, c, he, ite_false, sq_sqrt (off (show 1 < r by omega)).le]
  have hp : (0 : ℝ) < r := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ r by positivity)]

lemma upos {k : ℕ} (hk : k < n) : 0 < u n m h k := by
  have hp := edge_pos (m := m) (h := h) hk
  have hc := cpos (n-k)
  have hr : 0 < n-k := by omega
  have hn : 0 < n := by omega
  unfold u
  positivity

def step (n m h k : ℕ) :=
  ((n-k : ℕ) : ℝ) * ((β (n-k) (u n m h k) * diagFrame (n-k)) * p n m h k)^2

lemma one_step {k : ℕ} (hk : k < n) :
    (n : ℝ)*edge n m h k * (((n-k : ℕ) : ℝ)/((n-k : ℕ)+1 : ℝ))^3 ≤ step n m h k := by
  have hr : 0 < n-k := by omega
  unfold step p
  rw [mul_right_comm (β _ _), mul_pow, coefficient hr (upos hk).le]
  refine (mul_le_mul_of_nonneg_left (diagonal_cost hr)
    (mul_nonneg (Nat.cast_nonneg _) (edge_pos hk).le)).trans_eq ?_
  have hc := cpos (n-k)
  unfold u
  field_simp

lemma telescope (hn : m ≤ n) (h : ℕ) (l : ℕ) (hl : l ≤ m) :
    (n : ℝ)^l * gain n m h l * (((n-l+1 : ℕ) : ℝ)/(n+1 : ℝ))^3 ≤
      ∏ k ∈ range l, step n m h k := by
  induction l with
  | zero => simp [gain, div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  | succ l ih =>
    rw [prod_range_succ]
    have hr : 0 < n-l := by omega
    have he : n-(l+1)+1 = n-l := by omega
    have e := one_step (m := m) (h := h) (show l < n by omega)
    have hp := gain_pos (m := m) (h := h) (show l ≤ n by omega)
    have h1 := ih (by omega)
    have he' := edge_pos (m := m) (h := h) (show l < n by omega)
    refine le_trans ?_ (mul_le_mul h1 e (by positivity) (le_trans (by positivity) h1))
    rw [he, pow_succ, gain, prod_range_succ, gain, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp)

theorem lower (hm : 2 ≤ m) (hn : m ≤ n) (h : ℕ) :
    gain n m h m * (((n-m+1 : ℕ) : ℝ)/(n+1 : ℝ))^3 ≤
      Gram.q m n * ‖distinct (A n m h) m‖ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hg : ∀ w, (tree (p n m h) (q n m h) m).level w < m →
      (tree (p n m h) (q n m h) m).step w = step n m h (depth w) := by
    intro w hw
    change depth w < m at hw
    change (∑ i ∈ fresh w, (A n m h i (child w i) w)^2) = _
    have e (i : Fin n) (hi : i ∈ fresh w) : (A n m h i (child w i) w)^2 =
        ((β (n-depth w) (u n m h (depth w))*diagFrame (n-depth w))*p n m h (depth w))^2 := by
      rw [A, rising _ _ hw hi le_rfl, ite_eq_left rfl, q, frame_self (by omega)]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, count]
    rfl
  refine le_trans ?_ ((tree (p n m h) (q n m h) m).lower (step n m h) hg hn)
  rw [le_div_iff₀ (by positivity), mul_comm _ ((n:ℝ)^m), ← mul_assoc]
  exact telescope hn h m le_rfl
end Gram.Strings.Unsigned
