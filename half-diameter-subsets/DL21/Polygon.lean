module

public import DL21.Defs

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
namespace DL21

/-- Half the angular step times the index. -/
def angle (m i : ℕ) : ℝ := i * π / m
def vertex (m i : ℕ) : ℂ := Complex.exp (Complex.I * ↑(2 * angle m i))

lemma unit_vertex (m i : ℕ) : ‖vertex m i‖ = 1 := by
  unfold vertex
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma angle_strict {m : ℕ} (hm : 0 < m) : StrictMono (angle m) := by
  intro a b h
  unfold angle
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) pi_pos)
    (by positivity)

lemma angle_half {m d : ℕ} (h : 2*d < m) : angle m d < π/2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : (2 : ℝ)*d < m := by exact_mod_cast h
  unfold angle
  rw [div_lt_iff₀ hm]
  nlinarith [mul_lt_mul_of_pos_right hd pi_pos]

lemma chord {m i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    dist (vertex m i) (vertex m j) =
      2 * sin (angle m (min (j-i) (m-(j-i)))) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : vertex m j - vertex m i =
      (Complex.exp (Complex.I * ↑(2 * angle m (j-i))) - 1) * vertex m i := by
    rw [sub_mul, one_mul]
    unfold vertex
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 4
    unfold angle
    rw [Nat.cast_sub hij]
    ring
  have hs : sin (angle m (j-i)) = sin (angle m (min (j-i) (m-(j-i)))) := by
    rcases le_total (j-i) (m-(j-i)) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    have he : angle m (m-(j-i)) = π - angle m (j-i) := by
      unfold angle
      rw [Nat.cast_sub (show j-i ≤ m by omega)]
      field_simp
    rw [he, sin_pi_sub]
  rw [dist_comm, dist_eq_norm, e, norm_mul, unit_vertex, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    hs, Real.norm_eq_abs, abs_of_nonneg]
  apply mul_nonneg (by norm_num)
  apply sin_nonneg_of_nonneg_of_le_pi (by unfold angle; positivity)
  unfold angle
  rw [div_le_iff₀ hm, mul_comm π]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show min (j-i) (m-(j-i)) ≤ m by omega)) pi_pos.le

/-- Unwrap at the least occupied index. Indices near the far end stay put,
    while the initial block moves up by one full period. -/
lemma span {k m : ℕ} (hm : m+1 = 6*k) (s : Finset ℕ) (hs : s ⊆ range m)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → min (j-i) (m-(j-i)) < k) :
    s.card ≤ k := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let a := s.min' hne
  have ha : a ∈ s := s.min'_mem hne
  let f := fun i : ℕ => if i < a+k then i+m else i
  have bounds (i : ℕ) (hi : i ∈ s) : a ≤ i ∧ i < m ∧ min (i-a) (m-(i-a)) < k :=
    ⟨s.min'_le i hi, mem_range.mp (hs hi), h a ha i hi (s.min'_le i hi)⟩
  have near (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : f i < f j + k := by
    obtain ⟨_, _, _⟩ := bounds i hi
    obtain ⟨_, _, _⟩ := bounds j hj
    have p := h i hi j hj
    have q := h j hj i hi
    unfold f
    split_ifs <;> omega
  let t := s.image f
  have ht : t.Nonempty := hne.image f
  obtain ⟨j,hj,he⟩ := mem_image.mp (t.min'_mem ht : t.min' ht ∈ s.image f)
  have sub : t ⊆ Ico (t.min' ht) (t.min' ht + k) := by
    intro x hx
    refine mem_Ico.mpr ⟨t.min'_le x hx, ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ s.image f from hx)
    exact he ▸ near i hi j hj
  have hinj : Set.InjOn f s := by
    intro i hi j hj e
    have bi := bounds i hi
    have bj := bounds j hj
    unfold f at e
    split_ifs at e <;> omega
  rw [← card_image_of_injOn hinj]
  simpa [Nat.card_Ico] using card_le_card sub

end DL21
