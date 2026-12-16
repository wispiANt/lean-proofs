module

public import Mathlib.Tactic.LinearCombination
public import Gram.Average

@[expose] public section

open Matrix Finset Real
noncomputable section
namespace Gram.Strings.Unsigned
open Transfer Transfer.Unsigned
variable {n m h : ℕ}

def idx (m k : ℕ) : Fin (m+1) := ⟨min k m, by omega⟩

lemma collect (m : ℕ) (F : ℕ → ℝ) (hf : ∀ k < m, 0 ≤ F k) (x : V n → ℝ) :
    (∑ w ∈ active n m, F (depth w) * ∑ j ∈ fresh w, (x (child w j))^2) ≤
      ∑ z, prev F (idx m (depth z)).val * (x z)^2 := by
  let S := (active n m).sigma fresh
  let g := fun a : Σ _ : V n, Fin n => child a.1 a.2
  have inj : Set.InjOn g S := by
    intro a ha b hb e
    have h := child_inj (mem_sigma.mp ha).2 (mem_sigma.mp hb).2 e
    exact Sigma.ext h.2 (heq_of_eq h.1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image g)) ?_)
  · rw [sum_image inj]
    unfold S
    rw [sum_sigma]
    apply sum_le_sum
    intro w hw
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have he := (mem_filter.mp hw).2
    simp [g, child_depth hj, idx, min_eq_left (show depth w+1 ≤ m from he), prev]
  · intro z _ _
    apply mul_nonneg _ (sq_nonneg _)
    have hh : (idx m (depth z)).val ≤ m := by omega
    cases he : (idx m (depth z)).val with
    | zero => exact le_rfl
    | succ k => exact hf k (by omega)

lemma row (hn : m ≤ n) (f : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    let F := f ∘ idx m
    (U n m h *ᵥ f) i = (if i.val < m then L n m h F i.val else 0) +
      prev (R n m h F) i.val := by
  intro F
  let G := gain n m h
  let D := d n m h
  have hi : i.val ≤ m := by omega
  have hg : 0 < G i.val := gain_pos (hi.trans hn)
  have eq : F i.val = f i := by
    have : idx m i.val = i := Fin.ext (min_eq_left hi)
    simp [F, this]
  have up : (∑ j : Fin (m+1), (if a : i.val < m then
        if j = ⟨i.val+1, by omega⟩ then (1:ℝ) else 0 else 0)*G j.val/G i.val*f j)
      + 2*D i.val*f i = if i.val < m then L n m h F i.val else 0 := by
    by_cases a : i.val < m
    · have e : G (i.val+1) = G i.val * edge n m h i.val := prod_range_succ _ _
      have e' : F (i.val+1) = f ⟨i.val+1, by omega⟩ :=
        congrArg f (Fin.ext (min_eq_left a))
      simp [a, ite_mul, ite_div, e, hg.ne', L, left, D, d, eq, e']
      ring
    · simp [a, D, d]
  have lo : (∑ j : Fin (m+1), (if a : 0 < i.val then
        if j = ⟨i.val-1, by omega⟩ then 4*(prev D i.val)^2 else 0 else 0)*G j.val/G i.val*f j)
      + 2*prev D i.val*f i = prev (R n m h F) i.val := by
    by_cases ha : 0 < i.val
    · have h' : 0 < i := ha
      let k := i.val - 1
      have hk : k < m := by unfold k; omega
      have he : k+1 = i.val := by unfold k; omega
      have ep (v : ℕ → ℝ) : prev v i.val = v k := by rw [← he]; rfl
      have gk : 0 < G k := gain_pos (by omega)
      have ge : G i.val = G k * edge n m h k := by
        conv_lhs => rw [← he]
        exact prod_range_succ _ _
      have e' : F k = f ⟨k, by omega⟩ := congrArg f (Fin.ext (min_eq_left hk.le))
      simp only [dite_eq_left ha, ite_mul, zero_mul, ite_div, zero_div, sum_ite_eq', mem_univ,
        ite_true, ep, R, right, he, eq, e']
      change 4 * (D k)^2 * G k / G i.val * f ⟨k, by omega⟩ + 2*D k*f i = _
      have hp : 0 < n-k := by omega
      have hr : 0 < √(n-k : ℕ) := by positivity
      have hb := edge_pos (m := m) (h := h) (show k < n by omega)
      rw [ge, show D k = edge n m h k / √(n-k : ℕ) by simp [D,d,hk]]
      field_simp
      linear_combination -4 * f ⟨k, by omega⟩ * (sq_sqrt (show (0:ℝ) ≤ (↑(n-k : ℕ) : ℝ) by positivity))
    · have he : i.val = 0 := by omega
      simp [he, prev]
  change (∑ j, Y m (stay D) (down D) 1 i j * G j.val/G i.val*f j) = _
  rw [← up, ← lo]
  simp only [Y, of_apply, stay, down, one_pow, one_mul, add_mul, add_div,
    sum_add_distrib, ite_mul, zero_mul, ite_div, zero_div, sum_ite_eq', mem_univ,
    ite_true, mul_div_cancel_right₀ _ hg.ne']
  ring

lemma forms (hn : m ≤ n) (f : Fin (m+1) → ℝ) (hf : ∀ k, 0 ≤ f k) (x : V n → ℝ) :
    (∑ i, ∑ z, f (idx m (depth z)) * ((A n m h i *ᵥ x) z)^2) ≤ n *
      ∑ z, (U n m h *ᵥ f) (idx m (depth z)) * (x z)^2 := by
  let F := f ∘ idx m
  have hp (k : ℕ) (hk : k < m) : 0 ≤ R n m h F k :=
    mul_nonneg (edge_pos (by omega)).le (by
      have a : 0 ≤ F k := hf _
      have b : 0 ≤ F (k+1) := hf _
      unfold right
      positivity)
  refine (raw_bound hn F (fun _ => hf _) x).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  simp only [row hn, add_mul, sum_add_distrib]
  refine add_le_add ?_ (collect m _ hp x)
  rw [active, sum_filter]
  apply sum_le_sum
  intro w _
  by_cases e : depth w < m
  · simp [idx, e, min_eq_left e.le, F]
  · simp [idx, e, min_eq_right (le_of_not_gt e)]

end Gram.Strings.Unsigned
