module

public import Gram.Overlap

@[expose] public section

open Matrix Finset Real
noncomputable section
namespace Gram.Strings.Unsigned
open Transfer
variable {n m h : ℕ}

def form (m h : ℕ) (f : ℕ → ℝ) (x : V n → ℝ) (w : V n) (i : Fin n) :=
  K (n-depth w) (u n m h (depth w)) (f (depth w)) (f (depth w+1)) *
    (vec (p n m h) (q n m h) i w ⬝ᵥ x)^2

lemma single_label (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (x : V n → ℝ) (i : Fin n) :
    (∑ z, f (depth z) * ((A n m h i *ᵥ x) z)^2) ≤
      ∑ w ∈ parents m i, form m h f x w i := by
  refine le_trans (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (charge_output i z (p n m h) (q n m h) x m) (hf (depth z)))) ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  have e := mul_le_mul_of_nonneg_right (spend (m := m) (h := h) w i
    (mem_filter.mp hw).2.2 f hf) (sq_nonneg (vec (p n m h) (q n m h) i w ⬝ᵥ x))
  rw [Finset.sum_mul] at e
  simpa only [mul_pow, mul_assoc, form] using e

def L (n m h : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  edge n m h k * left (n-k) (f k) (f (k+1))
def R (n m h : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  edge n m h k * right (n-k) (f k) (f (k+1))

lemma single_block (hn : m ≤ n) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (x : V n → ℝ)
    (w : V n) (hw : depth w < m) :
    (∑ i ∈ fresh w, form m h f x w i) ≤ n *
      (L n m h f (depth w)*(x w)^2 +
        R n m h f (depth w)* ∑ j ∈ fresh w, (x (child w j))^2) := by
  have hk : depth w < n := by omega
  have hn' : 0 < n := by omega
  have he := block (count w) (by omega) (fun j => x (child w j)) (x w)
    (hf (depth w)) (hf (depth w+1)) (mul_pos (Nat.cast_pos.mpr hn')
      (edge_pos (m := m) (h := h) hk))
  simp only [form, expand, ← Finset.mul_sum, p, u]
  exact he.trans_eq (by unfold L R; ring)

def active (n m : ℕ) := univ.filter fun w : V n => depth w < m

lemma raw_bound (hn : m ≤ n) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (x : V n → ℝ) :
    (∑ i, ∑ z, f (depth z) * ((A n m h i *ᵥ x) z)^2) ≤ n *
      ∑ w ∈ active n m, (L n m h f (depth w)*(x w)^2 +
        R n m h f (depth w)* ∑ j ∈ fresh w, (x (child w j))^2) := by
  refine le_trans (sum_le_sum (fun i _ => single_label f hf x i)) ?_
  simp only [parents, sum_filter]
  rw [sum_comm, Finset.mul_sum, active, sum_filter]
  apply sum_le_sum
  intro w _
  by_cases hw : depth w < m
  · simp only [hw, true_and, ite_true, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact single_block hn f hf x w hw
  · simp [hw]

end Gram.Strings.Unsigned
