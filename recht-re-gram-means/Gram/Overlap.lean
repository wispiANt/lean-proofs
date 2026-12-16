module

public import Gram.Block

@[expose] public section

open Matrix Finset Real
noncomputable section
namespace Gram.Strings.Unsigned
variable {n m h : ℕ}

def χ (i : Fin n) (w z : V n) : ℝ := if z = w ∨ i ∈ fresh z then 2 else 1

lemma one_parent (i : Fin n) (w u z : V n) (hw : w ≠ z) (hu : u ≠ z)
    (a : ℕ → ℝ) (b : ℕ → Fin n → Fin n → ℝ)
    (h1 : vec a b i w z ≠ 0) (h2 : vec a b i u z ≠ 0) : w = u := by
  obtain ⟨j,hj,e⟩ := (support a b h1).resolve_left hw.symm
  obtain ⟨k,hk,e'⟩ := (support a b h2).resolve_left hu.symm
  exact (child_inj hj hk (e.symm.trans e')).2

lemma disjoint_sq (i : Fin n) (z : V n) (s : Finset (V n)) (hz : z ∉ s)
    (a : ℕ → ℝ) (b : ℕ → Fin n → Fin n → ℝ) (D : V n → ℝ) :
    (∑ w ∈ s, vec a b i w z * D w)^2 = ∑ w ∈ s, (vec a b i w z * D w)^2 := by
  rw [sq, Finset.sum_mul]
  apply sum_congr rfl
  intro w hw
  by_cases e : vec a b i w z = 0
  · simp [e]
  rw [sum_eq_single_of_mem w hw, sq]
  intro u hu he
  have hu' : vec a b i u z = 0 := by
    by_contra hf
    exact he (one_parent i u w z (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) a b hf e)
  rw [hu', zero_mul]

lemma charge_output (i : Fin n) (z : V n) (a : ℕ → ℝ) (b : ℕ → Fin n → Fin n → ℝ)
    (x : V n → ℝ) (m : ℕ) :
    ((family m a b i *ᵥ x) z)^2 ≤
      ∑ w ∈ parents m i, χ i w z * (vec a b i w z * (vec a b i w ⬝ᵥ x))^2 := by
  let D := fun w => vec a b i w ⬝ᵥ x
  have e : (family m a b i *ᵥ x) z = ∑ w ∈ parents m i, vec a b i w z * D w := by
    rw [family, sum_mulVec, Finset.sum_apply]
    apply sum_congr rfl
    intro w _
    rw [vecMulVec_mulVec]
    rfl
  rw [e]
  by_cases hz : z ∈ parents m i
  · have hi := (mem_filter.mp hz).2.2
    simp only [χ, hi, or_true, ite_true, ← Finset.mul_sum]
    rw [← add_sum_erase _ _ hz, ← add_sum_erase _ (fun w => (vec a b i w z *
      (vec a b i w ⬝ᵥ x))^2) hz, ← disjoint_sq i z _ (notMem_erase _ _) a b D]
    nlinarith [sq_nonneg (vec a b i z z * D z -
      ∑ w ∈ (parents m i).erase z, vec a b i w z * D w)]
  · rw [disjoint_sq i z _ hz]
    apply sum_le_sum
    intro w _
    exact le_mul_of_one_le_left (sq_nonneg _) (by unfold χ; split <;> norm_num)

lemma sum_support (w : V n) (F : V n → ℝ)
    (hs : ∀ z, F z ≠ 0 → z = w ∨ ∃ j ∈ fresh w, z = child w j) :
    ∑ z, F z = F w + ∑ j ∈ fresh w, F (child w j) := by
  have h : w ∉ (fresh w).image (child w) := by
    intro he
    obtain ⟨j,hj,e⟩ := mem_image.mp he
    have := child_depth hj
    rw [e] at this
    omega
  rw [← sum_image (f := F) (g := child w) (by
    intro i hi j hj e; exact (child_inj hi hj e).1), ← sum_insert h]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  by_contra he
  apply hz
  rcases hs z he with rfl|⟨j,hj,rfl⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image_of_mem _ hj)

lemma expand (w : V n) (i : Fin n) (x : V n → ℝ) :
    vec (p n m h) (q n m h) i w ⬝ᵥ x =
      p n m h (depth w) * x w + β (n-depth w) (u n m h (depth w)) *
        ∑ j ∈ fresh w, frame (n-depth w) i j * x (child w j) := by
  rw [dotProduct, sum_support w _ (fun z hz => support _ _ (mul_ne_zero_iff.mp hz).1),
    at_parent, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [at_child _ _ i hj, q, mul_assoc]

lemma spend (w : V n) (i : Fin n) (hi : i ∈ fresh w) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ z, f (depth z) * (χ i w z * (vec (p n m h) (q n m h) i w z)^2)) ≤
      K (n-depth w) (u n m h (depth w)) (f (depth w)) (f (depth w+1)) := by
  rw [sum_support w _ (by
    intro z hz
    apply support (p n m h) (q n m h) (i := i)
    intro e
    simp [e] at hz), at_parent]
  have e (j : Fin n) (hj : j ∈ fresh w) : χ i w (child w j) = charge i j := by
    have he : child w j ≠ w := by
      intro ee; have := child_depth hj; rw [ee] at this; omega
    have hh : i ∈ fresh (child w j) ↔ i ≠ j := by
      simp [fresh, word_child hj, show i ∉ word w by simpa [fresh] using hi]
    unfold χ charge
    simp only [hh]
    split_ifs <;> tauto
  unfold K
  rw [show χ i w w = 2 by simp [χ], p, show ∀ a b : ℝ, a * (2*b) = 2*a*b by intros; ring]
  apply add_le_add_right
  have h1 := mul_le_mul_of_nonneg_right (frame_charge (count w) hi)
    (show 0 ≤ f (depth w+1) * (β (n-depth w) (u n m h (depth w)))^2 from
      mul_nonneg (hf _) (sq_nonneg _))
  rw [Finset.sum_mul] at h1
  refine le_trans ?_ (h1.trans_eq (by ring))
  apply sum_le_sum
  intro j hj
  rw [child_depth hj, e j hj, at_child _ _ i hj, q]
  exact le_of_eq (by ring)
end Gram.Strings.Unsigned
