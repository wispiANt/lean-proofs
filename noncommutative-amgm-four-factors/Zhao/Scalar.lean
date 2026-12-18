module

public import Zhang.Numerals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Real Gram estimates. No eigenvalue selection is needed. -/
noncomputable section
open Finset
namespace Zhao

open scoped AMGMNumerals in
def endpoint (m : ℕ) : ℝ := (m - 1 : ℝ) / (4 * m)

variable {n : ℕ}
abbrev Arr (n : ℕ) := Fin n → Fin n → ℝ

def pair (X Y : Arr n) := ∑ i, ∑ j, X i j * Y i j

def outer (x : Fin n → ℝ) : Arr n := fun i j => x i * x j

def diag (x : Fin n → ℝ) : Arr n := fun i j => if i = j then x i else 0

def J (q : Fin n → ℝ) : Arr n := diag (fun i => q i ^ 2) - outer q

lemma pp (p : Fin n → ℝ) : pair (outer p) (outer p) = (∑ i, p i ^ 2)^2 := by
  unfold pair outer
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma dp (x : Fin n → ℝ) (B : Arr n) : pair (diag x) B = ∑ i, x i * B i i := by
  simp [pair, diag, ite_mul]

lemma jp (q : Fin n → ℝ) (B : Arr n) :
    pair (J q) B = ∑ i, q i ^ 2 * B i i - pair (outer q) B := by
  rw [← dp (fun i => q i ^ 2)]
  simp only [J, pair, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma jj (q : Fin n → ℝ) : pair (J q) (J q) = (∑ i, q i ^ 2)^2 - ∑ i, (q i ^ 2)^2 := by
  rw [jp, show pair (outer q) (J q) = pair (J q) (outer q) by
    unfold pair; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm .., jp, pp]
  simp [J, outer, diag, sq]

lemma square (L P B : Arr n) (a b : ℝ) :
    (∑ i, ∑ j, (L i j + a * P i j - b * B i j)^2) =
      pair L L + 2*a*pair L P - 2*b*pair L B + a^2*pair P P +
        b^2*pair B B - 2*a*b*pair P B := by
  simp only [pair, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The two tests B and -ppᵀ have nonpositive mutual product. -/
lemma dim_bound (L B : Arr n) (p : Fin n → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hp : ∑ i, p i ^ 2 ≤ 1) (hb : pair B B ≤ (d : ℝ) - 1)
    (hc : 0 ≤ pair (outer p) B) (hl : pair L B ≤ -pair L (outer p)) :
    pair L B - pair L L ≤ endpoint d := by
  let a := ((d : ℝ)-1)/(2*d)
  let b := 1/(2*(d : ℝ))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hab : 2*a + 2*b = 1 := by unfold a b; field_simp; ring
  have he : a^2 + b^2*((d : ℝ)-1) = endpoint d := by unfold a b endpoint; field_simp; ring
  have h := square L (outer p) B a b
  have hn := (sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ)
    fun j _ => sq_nonneg (L i j + a * outer p i j - b * B i j))
  rw [h, pp] at hn
  have hp2 : (∑ i, p i ^ 2)^2 ≤ 1 := by
    nlinarith [sum_nonneg (s := univ) fun i _ => sq_nonneg (p i)]
  nlinarith only [hn, mul_le_mul_of_nonneg_left hp2 (sq_nonneg a),
    mul_le_mul_of_nonneg_left hb (sq_nonneg b), mul_le_mul_of_nonneg_left hl ha,
    mul_nonneg (mul_nonneg ha (show 0 ≤ b by unfold b; positivity)) hc,
    congrArg (· * pair L B) hab, he]

def err (q p : Fin n → ℝ) (i j : Fin n) :=
  J q i j + (1/2:ℝ) * outer p i j - 1/(2*(n:ℝ)) * diag (fun _ => 1) i j

lemma expansion (q p : Fin n → ℝ) (hn : 2 ≤ (n : ℝ)) :
    (∑ i, ∑ j, err q p i j ^ 2) =
      pair (J q) (J q) + pair (J q) (outer p) + endpoint n -
        (1 - ∑ i, p i ^ 2) * (1 + ∑ i, p i ^ 2 - 2/(n : ℝ)) / 4 := by
  let I : Arr n := diag (fun _ => 1)
  have hI (X : Arr n) : pair X I = ∑ i, X i i := by
    simp [pair, I, diag, mul_ite]
  unfold err
  rw [square, pp, hI, hI, hI]
  simp [J, outer, diag, endpoint, sq]
  have hn0 : 0 < (n:ℝ) := by linarith
  field_simp
  ring

lemma part {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ ∑ j, f j := single_le_sum (fun j _ => hf j) (mem_univ i)

structure Near (q p D : Fin n → ℝ) (δ : ℝ) : Prop where
  size : 2 ≤ (n:ℝ)
  pos : 0 ≤ δ
  small : (n:ℝ) * δ ≤ 1/8
  qpos : ∀ i, 0 ≤ q i
  dpos : ∀ i, 0 ≤ D i
  qsum : ∑ i, q i ^ 2 ≤ 1
  psum : ∑ i, p i ^ 2 ≤ 1
  loss : endpoint n - δ^2 ≤
    -pair (J q) (outer p) - (∑ i, q i ^ 2 * D i) - pair (J q) (J q)

namespace Near
variable {q p D : Fin n → ℝ} {δ : ℝ} (h : Near q p D δ)
include h

lemma budget :
    (∑ i, ∑ j, err q p i j ^ 2) + (∑ i, q i ^ 2 * D i) +
    (1 - ∑ i, p i ^ 2) * (1 + ∑ i, p i ^ 2 - 2/(n : ℝ)) / 4 ≤ δ^2 := by
  rw [expansion q p h.size]
  linarith only [h.loss]

lemma basic :
    (∑ i, ∑ j, err q p i j ^ 2) ≤ δ^2 ∧ (∑ i, q i ^ 2 * D i) ≤ δ^2 := by
  have h2 : 2/(n : ℝ) ≤ 1 := (div_le_iff₀ (by linarith [h.size] : 0 < (n:ℝ))).2
    (by linarith [h.size])
  have hr := mul_nonneg (sub_nonneg.mpr h.psum)
    (show 0 ≤ 1 + ∑ i, p i ^ 2 - 2/(n:ℝ) by
      linarith [sum_nonneg (s := univ) fun i _ => sq_nonneg (p i)])
  have hd := sum_nonneg (s := univ) fun i _ => mul_nonneg (sq_nonneg (q i)) (h.dpos i)
  have he := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ =>
    sq_nonneg (err q p i j)
  constructor <;> linarith [h.budget]

lemma entry (i j : Fin n) : |err q p i j| ≤ δ := by
  have he := (part (fun k => sq_nonneg (err q p i k)) j).trans
    ((part (fun l => sum_nonneg (s := univ) fun k _ => sq_nonneg (err q p l k)) i).trans h.basic.1)
  nlinarith [sq_abs (err q p i j), h.pos]

lemma diagonal (i : Fin n) : |p i ^ 2 - 1/(n:ℝ)| ≤ 2*δ := by
  have ha := abs_le.mp (h.entry i i)
  simp [err, J, diag, outer] at ha
  rw [abs_le]
  rw [one_div]
  norm_num at ha
  constructor <;> linarith

lemma prod (i j : Fin n) :
    1/(n:ℝ) - 2*δ ≤ p i * p j ∧ p i * p j ≤ 1/(n:ℝ) + 2*δ := by
  have hn := h.size
  have h0 : 0 < (n:ℝ) := by linarith
  have hs : 8*δ ≤ 1/(n:ℝ) := (le_div_iff₀ h0).2 (by nlinarith [h.small])
  have hi := abs_le.mp (h.diagonal i)
  have hj := abs_le.mp (h.diagonal j)
  refine ⟨?_, by nlinarith [sq_nonneg (p i - p j)]⟩
  by_cases hij : i = j
  · subst j; nlinarith
  have he := abs_le.mp (h.entry i j)
  simp only [err, J, Pi.sub_apply, diag, ite_eq_right hij, outer] at he
  have hm := mul_le_mul (show 1/(n:ℝ) - 2*δ ≤ p i ^ 2 by linarith)
    (show 1/(n:ℝ) - 2*δ ≤ p j ^ 2 by linarith) (by linarith [h.pos]) (sq_nonneg _)
  have hp : -(1/(n:ℝ) - 2*δ) < p i * p j := by
    linarith [mul_nonneg (h.qpos i) (h.qpos j), h.pos, one_div_pos.mpr h0]
  by_contra! hh
  nlinarith only [hm, mul_pos (sub_pos.mpr hp) (sub_pos.mpr hh)]

lemma qprod (i j : Fin n) (hij : i ≠ j) :
    |q i * q j - 1/(n:ℝ)/2| ≤ 2*δ := by
  have he := abs_le.mp (h.entry i j)
  simp only [err, J, Pi.sub_apply, diag, ite_eq_right hij, outer] at he
  rw [abs_le]
  constructor <;> linarith [h.prod i j]

lemma other (i : Fin n) : ∃ j, i ≠ j := by
  have hn : 2 ≤ n := by exact_mod_cast h.size
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, hj.symm⟩

lemma traceD : ∑ i, D i ≤ 16 * ((n:ℝ)*δ)^2 := by
  have hn : 0 < (n:ℝ) := by linarith [h.size]
  calc
    _ ≤ ∑ i, (16*(n:ℝ)^2) * (q i ^ 2 * D i) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨j, hj⟩ := h.other i
      have hq : q j ≤ 1 := by
        have := (part (fun k => sq_nonneg (q k)) j).trans h.qsum
        nlinarith
      have hb : 1/(n:ℝ)/4 ≤ q i := by
        have hs : 8*δ ≤ 1/(n:ℝ) := (le_div_iff₀ hn).2 (by nlinarith [h.small])
        nlinarith [abs_le.mp (h.qprod i j hj), h.qpos i]
      have hc : 1 ≤ 4*(n:ℝ)*q i := by
        field_simp at hb
        linarith
      have hd : 1 ≤ 16*(n:ℝ)^2 * q i ^ 2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hd (h.dpos i)]
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left h.basic.2 (show 0 ≤ 16*(n:ℝ)^2 by positivity)]

lemma variance : 1 - (∑ i, p i)^2 / (n:ℝ) ≤ 8 * ((n:ℝ)*δ)^2 := by
  have hn := h.size
  have h0 : 0 < (n:ℝ) := by linarith
  have hs : 8*δ ≤ 1/(n:ℝ) := (le_div_iff₀ h0).2 (by nlinarith [h.small])
  have hl : 3/4 ≤ ∑ i, p i ^ 2 := by
    have hd := sum_le_sum (s := univ) fun i _ =>
      show 1/(n:ℝ) - 2*δ ≤ p i ^ 2 by linarith [abs_le.mp (h.diagonal i)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
    rw [mul_sub, mul_one_div_cancel h0.ne'] at hd
    linarith [h.small]
  have ht : 1 - ∑ i, p i ^ 2 ≤ 8 * δ^2 := by
    have h2 : 2/(n : ℝ) ≤ 1 := (div_le_iff₀ h0).2 (by linarith)
    have hd := sum_nonneg (s := univ) fun i _ => mul_nonneg (sq_nonneg (q i)) (h.dpos i)
    have he := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ =>
      sq_nonneg (err q p i j)
    nlinarith only [h.budget, hd, he, mul_nonneg (sub_nonneg.mpr h.psum)
      (show 0 ≤ 1 + ∑ i, p i ^ 2 - 2/(n:ℝ) - 1/2 by linarith)]
  have hdiff (i j : Fin n) : (p i - p j)^2 ≤ 8*(n:ℝ)*δ^2 := by
    have hi := abs_le.mp (h.diagonal i)
    have hj := abs_le.mp (h.diagonal j)
    have hb : 2/(n:ℝ) ≤ (p i + p j)^2 := by
      rw [show 2/(n:ℝ) = 2*(1/(n:ℝ)) by ring]
      nlinarith [h.prod i j, h.pos]
    have hd : (p i ^ 2 - p j ^ 2)^2 ≤ (4*δ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 4*δ - (p i ^ 2 - p j ^ 2) by linarith)
        (show 0 ≤ 4*δ + (p i ^ 2 - p j ^ 2) by linarith)]
    have hx := mul_le_mul_of_nonneg_right hb (sq_nonneg (p i - p j))
    field_simp at hx
    nlinarith only [hx, mul_le_mul_of_nonneg_left hd h0.le]
  have hu := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hdiff i j
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul] at hu
  have hδ : 8 * δ^2 ≤ 4 * ((n:ℝ)*δ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg δ)]
  field_simp
  nlinarith only [hu, mul_le_mul_of_nonneg_left (ht.trans hδ) h0.le]

lemma coordinate (c : ℝ) (hc : 0 ≤ c) (hc2 : c^2 = 1/(n:ℝ)/2)
    (hd : ∀ i j, |q i - q j| ≤ 10*((n:ℝ)*δ)) (i : Fin n) :
    |q i - c| ≤ 12*((n:ℝ)*δ) := by
  have hn := h.size
  have h0 : 0 < (n:ℝ) := by linarith
  have hnc : 1 ≤ n*c := by
    have hc' := hc2
    field_simp at hc'
    nlinarith [mul_nonneg h0.le hc, congrArg (fun a : ℝ => a*n) hc']
  have hh (a : ℝ) (ha : 0 ≤ a) (hb : a^2 - c^2 ≤ 2*δ) :
      a - c ≤ 2*((n:ℝ)*δ) := by
    by_contra! hn'
    nlinarith [mul_lt_mul_of_pos_right hn' (show 0 < c by nlinarith),
      mul_le_mul_of_nonneg_right hnc h.pos, mul_nonneg ha (show 0 ≤ a-c by nlinarith [mul_nonneg h0.le h.pos])]
  have hg (a : ℝ) (ha : 0 ≤ a) (hb : c^2 - a^2 ≤ 2*δ) :
      c - a ≤ 2*((n:ℝ)*δ) := by
    by_contra! hn'
    have := mul_nonneg h0.le h.pos
    nlinarith [mul_lt_mul_of_pos_right hn' (show 0 < c by nlinarith),
      mul_le_mul_of_nonneg_right hnc h.pos, mul_nonneg ha (show 0 ≤ c-a by linarith)]
  obtain ⟨j, hj⟩ := h.other i
  have hp := abs_le.mp (h.qprod i j hj)
  have h1 := abs_le.mp (hd i j)
  have h2 := mul_nonneg h0.le h.pos
  rw [abs_le]
  rcases le_total (q i) (q j) with hle | hle
  · constructor
    · linarith [hg _ (h.qpos j) (by nlinarith [h.qpos j])]
    · linarith [hh _ (h.qpos i) (by nlinarith [h.qpos i])]
  · constructor
    · linarith [hg _ (h.qpos i) (by nlinarith [h.qpos i])]
    · linarith [hh _ (h.qpos j) (by nlinarith [h.qpos j])]
end Near
end Zhao
