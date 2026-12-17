module

public import EvenHulls.Common
public import Mathlib.Order.Sigma

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset Real
variable {m : ℕ}

def pushCounts (c : Fin m → ℕ) (f : Fin m → Fin m) (j : Fin m) : ℕ :=
  ∑ i : Fin m with f i = j, c i

theorem pushCounts_sum (c : Fin m → ℕ) (f : Fin m → Fin m) :
    ∑ j, pushCounts c f j = ∑ i, c i := sum_fiberwise univ f c

theorem pushCounts_weight (c : Fin m → ℕ) (f : Fin m → Fin m) (g : Fin m → ℝ) :
    ∑ j, (pushCounts c f j : ℝ) * g j = ∑ i, (c i : ℝ) * g (f i) := by
  unfold pushCounts
  simp_rw [Nat.cast_sum, sum_mul]
  rw [← sum_fiberwise univ f (fun i => (c i : ℝ) * g (f i))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def lineSin (i j : Fin m) : ℝ := |sin (((j.val : ℝ) - i.val) * (π / m))|
def projSin (i : Fin m) : ℝ := sin ((2 * (i.val : ℝ) + 1) * alpha m)

lemma score_pushCounts (c : Fin m → ℕ) (f : Fin m → Fin m) :
    score m (pushCounts c f) =
    (∑ i, ∑ j, (c i : ℝ) * c j * lineSin (f i) (f j)) / 4 +
    ∑ i, (c i : ℝ) * radius m * projSin (f i) := by
  change (∑ i, ∑ j, (pushCounts c f i : ℝ) * pushCounts c f j * lineSin i j) / 4 +
    (∑ i, (pushCounts c f i : ℝ) * radius m * projSin i) = _
  simp_rw [mul_assoc, ← mul_sum, pushCounts_weight]

lemma lineSin_symm (i j : Fin m) : lineSin i j = lineSin j i := by
  unfold lineSin
  rw [← neg_sub, neg_mul, sin_neg, abs_neg]

private lemma angle_data (hm : 0 < m) :
    0 < π / m ∧ (m : ℝ) * (π / m) = π ∧ alpha m = (π / m) / 2 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  refine ⟨by positivity, by field_simp, ?_⟩
  unfold alpha
  field_simp

lemma lineSin_shift {i j k : Fin m} (h : 2*i.val + m < 2*j.val)
    (hk : k.val = i.val + 1) : lineSin i j ≤ lineSin k j := by
  obtain ⟨hp, he, _⟩ := angle_data (m := m) (by omega)
  have h₁ : 2*(i.val : ℝ) + m + 1 ≤ 2*j.val := by exact_mod_cast (show 2*i.val + m + 1 ≤ 2*j.val by omega)
  have h₂ : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
  have h₃ : (k.val : ℝ) = i.val + 1 := by exact_mod_cast hk
  let x := ((j.val : ℝ) - i.val) * (π / m)
  let y := ((j.val : ℝ) - k.val) * (π / m)
  have hx : x ≤ π := by
    unfold x
    exact (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i.val] : (j.val : ℝ) - i.val ≤ m) hp.le).trans he.le
  have hy : y ≤ x := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    linarith
  have hxy : π ≤ x + y := by
    unfold x y
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le,
      congrArg (fun t => t * (π / m)) h₃]
  change |sin x| ≤ |sin y|
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) hx)]
  apply le_trans _ (le_abs_self _)
  by_cases h : y ≤ π / 2
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
  · rw [← sin_pi_sub x, ← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

lemma projSin_shift {i j k : Fin m} (h : 2*i.val + m < 2*j.val)
    (hk : k.val = i.val + 1) : projSin i < projSin k := by
  obtain ⟨hp, he, ha⟩ := angle_data (m := m) (by omega)
  have h₁ : 2*(k.val : ℝ) + 1 ≤ m := by exact_mod_cast (show 2*k.val + 1 ≤ m by omega)
  have h₂ : (i.val : ℝ) < k.val := by exact_mod_cast (show i.val < k.val by omega)
  unfold projSin
  rw [ha]
  apply sin_lt_sin_of_lt_of_le_pi_div_two
  · exact le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0) (by positivity)
  · linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · exact mul_lt_mul_of_pos_right (by linarith) (by positivity)


theorem optimal_gap {c : Fin m → ℕ}
    (hmax : ∀ d, (∑ i, d i) = ∑ i, c i → score m d ≤ score m c)
    {a b : Fin m} (ha : 0 < c a)
    (hg : ∀ i, 0 < c i → i ≤ a ∨ b ≤ i) :
    2 * b.val ≤ 2 * a.val + m := by
  by_contra! h
  let f : Fin m → Fin m := fun i =>
    if hi : i ≤ a then ⟨i.val+1, by omega⟩ else i
  have hlow : ∀ i, i ≤ a → (f i).val = i.val + 1 := by
    intro i hi; simp [f, hi]
  have hhigh : ∀ i, b ≤ i → f i = i := by
    intro i hi; simp [f, show ¬ i ≤ a by omega]
  have hpair : ∀ i j, 0 < c i → 0 < c j → lineSin i j ≤ lineSin (f i) (f j) := by
    intro i j hi hj
    rcases hg i hi with hi|hi <;> rcases hg j hj with hj|hj
    · unfold lineSin
      rw [hlow i hi, hlow j hj, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]
    · rw [hhigh j hj]
      exact lineSin_shift (by omega) (hlow i hi)
    · rw [hhigh i hi, lineSin_symm, lineSin_symm i (f j)]
      exact lineSin_shift (by omega) (hlow j hj)
    · rw [hhigh i hi, hhigh j hj]
  obtain ⟨hp, he, hal⟩ := angle_data (m := m) (by omega)
  have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < radius m := by
    unfold radius
    have hc : 0 < cos (alpha m) := cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos], by linarith [mul_lt_mul_of_pos_right hm hp]⟩
    positivity
  apply (hmax (pushCounts c f) (pushCounts_sum c f)).not_gt
  rw [score_pushCounts]
  unfold score
  apply add_lt_add_of_le_of_lt
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hi : c i = 0
    · simp [hi]
    by_cases hj : c j = 0
    · simp [hj]
    exact mul_le_mul_of_nonneg_left (hpair i j (by omega) (by omega)) (by positivity)
  · apply sum_lt_sum
    · intro i _
      by_cases hi : c i = 0
      · simp [hi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases hg i (by omega) with hi|hi
      · exact (projSin_shift (j := b) (by omega) (hlow i hi)).le
      · rw [hhigh i hi]; exact le_rfl
    · exact ⟨a, mem_univ _, mul_lt_mul_of_pos_left (projSin_shift h (hlow a le_rfl))
        (by positivity)⟩


variable {s : ℕ}

theorem sorted_steps (c : Fin m → ℕ) (hc : ∑ i, c i = s)
    (hmax : ∀ d, (∑ i, d i) = ∑ i, c i → score m d ≤ score m c) :
    ∃ f : Fin s → Fin m, Monotone f ∧
      (∀ g : Fin m → ℝ, ∑ j, g (f j) = ∑ i, (c i : ℝ) * g i) ∧
      (∀ i j, i.val + 1 = j.val → 2 * (f j).val ≤ 2 * (f i).val + m) := by
  let X := Σ i, Fin (c i)
  let : Fintype (Lex X) := Fintype.ofEquiv X toLex
  have hcard : Fintype.card (Lex X) = s := by
    rw [Fintype.card_congr (ofLex : Lex X ≃ X)]
    simpa [X, Fintype.card_sigma] using hc
  let e := Fintype.orderIsoFinOfCardEq (Lex X) hcard
  let E := e.toEquiv.trans (ofLex : Lex X ≃ X)
  let f := fun i => (E i).1
  have hmono : Monotone f := by
    intro i j h
    rcases Sigma.Lex.le_def.mp (e.monotone h) with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  refine ⟨f, hmono, ?_, ?_⟩
  · intro g
    change (∑ j, (fun x : X => g x.1) (E j)) = _
    refine (E.sum_comp (fun x : X => g x.1)).trans ?_
    simp [X, Fintype.sum_sigma]
  · intro i j hij
    apply optimal_gap hmax (Nat.zero_lt_of_lt (E i).2.isLt)
    intro k hk
    obtain ⟨l, hl⟩ := E.surjective ⟨k, ⟨0,hk⟩⟩
    have he : f l = k := by simp [f, hl]
    rw [← he]
    rcases (show l ≤ i ∨ j ≤ l by omega) with h|h
    · exact .inl (hmono h)
    · exact .inr (hmono h)

def stepDir (i : Fin m) : Point := unit (i.val * (π / m))

lemma step_dot (i j : Fin m) :
    dot (stepDir i) (stepDir j) = cos (((j.val : ℝ) - i.val) * (π / m)) := by
  rw [sub_mul, cos_sub]
  simp [stepDir, unit, dot, mul_comm]

lemma step_dot_nonneg {i j : Fin m}
    (h : 2*i.val ≤ 2*j.val + m) (h' : 2*j.val ≤ 2*i.val + m) :
    0 ≤ dot (stepDir i) (stepDir j) := by
  obtain ⟨hp, he, _⟩ := angle_data (m := m) (by omega)
  have h₁ : 2*(i.val : ℝ) ≤ 2*j.val + m := by exact_mod_cast h
  have h₂ : 2*(j.val : ℝ) ≤ 2*i.val + m := by exact_mod_cast h'
  rw [step_dot]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · linarith [mul_le_mul_of_nonneg_right h₂ hp.le]

lemma step_dot_pair {a b g : Fin m} (ha : a ≤ g) (hb : g ≤ b)
    (h : 2*b.val ≤ 2*a.val + m) :
    1 ≤ dot (stepDir g) (stepDir a) + dot (stepDir g) (stepDir b) := by
  obtain ⟨hp, he, _⟩ := angle_data (m := m) (by omega)
  let x := ((g.val : ℝ) - a.val) * (π / m)
  let y := ((b.val : ℝ) - g.val) * (π / m)
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha)) hp.le
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hb)) hp.le
  have h₁ : 2*(b.val : ℝ) ≤ 2*a.val + m := by exact_mod_cast h
  have hxy : x + y ≤ π/2 := by
    unfold x y
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  have h₂ := cos_le_cos_of_nonneg_of_le_pi hy
    (by linarith [pi_pos] : π/2 - x ≤ π) (by linarith)
  rw [cos_pi_div_two_sub] at h₂
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(π/2) ≤ x by linarith [pi_pos]) (by linarith)
  have hs := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  rw [step_dot, step_dot, ← neg_sub, neg_mul, cos_neg]
  change 1 ≤ cos x + cos y
  nlinarith [cos_sq_add_sin_sq x, sin_le_one x, cos_le_one x]

/-- Every nonempty consecutive subwalk projects to length at least one
on some grid normal. The central normal works if steps straddle it. -/
theorem sorted_separated {f : Fin s → Fin m} (hmono : Monotone f)
    (hgap : ∀ i j, i.val + 1 = j.val → 2 * (f j).val ≤ 2 * (f i).val + m)
    {T : Finset (Fin s)} (ht : T.Nonempty)
    (hconv : ∀ i ∈ T, ∀ j ∈ T, ∀ k, i ≤ k → k ≤ j → k ∈ T) :
    ∃ g : Fin m, 1 ≤ dot (stepDir g) (∑ i ∈ T, stepDir (f i)) := by
  obtain ⟨l, hl⟩ := ht
  let g : Fin m := ⟨m/2, by have := (f l).isLt; omega⟩
  have hg : g.val = m/2 := rfl
  have hsum : ∀ u : Fin m, dot (stepDir u) (∑ i ∈ T, stepDir (f i)) =
      ∑ i ∈ T, dot (stepDir u) (stepDir (f i)) := by
    intro u
    simp [dot, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_add_distrib]
  have hsingle : ∀ i ∈ T, (∀ j ∈ T, 0 ≤ dot (stepDir (f i)) (stepDir (f j))) →
      1 ≤ dot (stepDir (f i)) (∑ j ∈ T, stepDir (f j)) := by
    intro i hi hn
    rw [hsum]
    simpa [step_dot] using single_le_sum hn hi
  by_cases h₁ : ∀ i ∈ T, f i ≤ g
  · obtain ⟨i,hi,hmin⟩ := T.exists_min_image f ⟨l,hl⟩
    refine ⟨f i, hsingle i hi ?_⟩
    intro j hj
    have := hmin j hj
    have := h₁ j hj
    apply step_dot_nonneg <;> omega
  by_cases h₂ : ∀ i ∈ T, g < f i
  · obtain ⟨i,hi,hmax⟩ := T.exists_max_image f ⟨l,hl⟩
    refine ⟨f i, hsingle i hi ?_⟩
    intro j hj
    have := hmax j hj
    have := h₂ j hj
    apply step_dot_nonneg <;> omega
  push Not at h₁ h₂
  obtain ⟨p,hp,hp'⟩ := h₁
  obtain ⟨q,hq,hq'⟩ := h₂
  obtain ⟨i,hi,hmax⟩ := (T.filter fun i => f i ≤ g).exists_max_image id
    ⟨q, mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  have hip : i < p := hmono.reflect_lt (hi'.trans_lt hp')
  let j : Fin s := ⟨i.val+1, by omega⟩
  have he : i.val+1 = j.val := rfl
  have hj : j ∈ T := hconv i hi p hp j (by omega) (by omega)
  have hj' : g < f j := by
    by_contra! h
    have hji : j ≤ i := hmax j (mem_filter.mpr ⟨hj,h⟩)
    omega
  refine ⟨g, ?_⟩
  rw [hsum]
  have hs : ({i,j} : Finset (Fin s)) ⊆ T := insert_subset hi (singleton_subset_iff.mpr hj)
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun x => dot (stepDir g) (stepDir (f x)))
    hs (fun x _ _ => step_dot_nonneg (by omega) (by omega))
  rw [sum_pair (show i ≠ j by omega)] at hle
  exact (step_dot_pair hi' hj'.le (hgap i j he)).trans hle

end EvenHulls
