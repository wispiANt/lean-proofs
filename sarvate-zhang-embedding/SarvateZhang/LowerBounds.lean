module

public import SarvateZhang.LowerCount
public import SarvateZhang.Inputs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

variable {m n lam s : ℕ}

private theorem works_leave (h : OpenClass m n lam) (hw : Works m n lam s) :
    ∃ D : Blocks (OldNew m n s), IsLeave lam D :=
  (works_iff_exists_leave (gdd_exists h)).mp hw

theorem works_even_extra (h : OpenClass m n lam) (hw : Works m n lam s) : s % 2 = 0 := by
  obtain ⟨D, hD⟩ := works_leave h hw
  exact even_extra_of_leave hD h

theorem works_extra_residues (h : OpenClass m n lam) (hw : Works m n lam s) :
    (m % 6 = 3 → s % 6 = 0 ∨ s % 6 = 4) ∧
    (m % 6 = 1 → s % 6 = 2 ∨ s % 6 = 4) := by
  obtain ⟨D, hD⟩ := works_leave h hw
  exact extra_residues_of_leave hD h (gdd_exists h)

theorem not_works_zero (h : OpenClass m n lam) : ¬ Works m n lam 0 := by
  intro hw
  obtain ⟨D, hD⟩ := works_leave h hw
  exact not_isLeave_zero h hD

theorem works_group_count_budget (h : OpenClass m n lam) (hw : Works m n lam s) :
    m ≤ lam * (s - 1) := by
  have hs : 0 < s := by
    by_contra hn
    have : s = 0 := by omega
    subst s
    exact not_works_zero h hw
  obtain ⟨D, hD⟩ := works_leave h hw
  simpa [Nat.mul_comm] using group_count_budget hD h hs

private theorem sum_edges_lower {D : Blocks (OldNew m n s)}
    {k : ℕ} (hk : ∀ i, k ≤ groupEdges D i) : m * k ≤ ∑ i, groupEdges D i := calc
  m * k = ∑ _ : Fin m, k := by simp
  _ ≤ _ := Finset.sum_le_sum fun i _ => hk i

private theorem choose_mod_three (hn : n % 6 = 5) : n.choose 2 % 3 = 1 := by
  have ht := congrArg (fun k : ℕ => k % 3) (twice_choose n)
  change (2 * n.choose 2) % 3 = (n * (n - 1)) % 3 at ht
  rw [Nat.mul_mod 2, Nat.mul_mod n, show n % 3 = 2 by omega, show (n - 1) % 3 = 1 by omega] at ht
  omega

theorem group_edges_residue {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (hn : n % 6 = 5) (i : Fin m) :
    ((lam % 3) * (1 + 2 * (s % 3)) + groupEdges D i) % 3 = 0 := by
  have hc := Nat.dvd_iff_mod_eq_zero.mp (group_pair_congruence hD i)
  rw [Nat.add_mod _ (groupEdges D i), Nat.mul_mod lam, Nat.add_mod (n.choose 2),
    choose_mod_three hn, Nat.mul_mod n, show n % 3 = 2 by omega] at hc
  rw [Nat.add_mod _ (groupEdges D i), Nat.mul_mod (lam % 3), Nat.mod_mod]
  have he : (1 + 2 * (s % 3) % 3) % 3 = (1 + 2 * (s % 3)) % 3 := by omega
  rw [he] at hc
  simpa only [← Nat.add_mod] using hc

/-- Two-point embeddings require the Challenge's two-point condition. -/
theorem two_point_necessary (h : OpenClass m n lam) (hw : Works m n lam 2) :
    TwoPointCondition m lam := by
  obtain ⟨D, hD⟩ := works_leave h hw
  have deg_le (x : Fin 2) (i : Fin m) : groupNewDegree D i x ≤ groupEdges D i :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hlower (i : Fin m) : lam % 6 ≤ groupEdges D i := by
    have hd := sum_group_new_degree (D := D) i
    rw [Fin.sum_univ_two] at hd
    have he : groupNewDegree D i 0 = groupEdges D i := by
      have := deg_le 0 i
      have := deg_le 1 i
      omega
    have ho := group_new_degree_odd_of_leave hD h i 0
    rw [he] at ho
    have hr := group_edges_residue hD h.2.2.1 i
    norm_num at hr
    rcases h.2.2.2 with h1 | h5
    · rw [h1]; omega
    · rw [h5]
      have hl : lam % 3 = 2 := by omega
      rw [hl] at hr
      omega
  refine ⟨?_, ?_⟩
  · rcases h.2.1 with hm | hm
    · exact hm
    · have := (works_extra_residues h hw).1 hm
      omega
  · exact (sum_edges_lower hlower).trans_eq (two_new_edge_total hD)

/-- Four-point embeddings need at least three new pairs per group. -/
theorem four_point_necessary (h : OpenClass m n lam) (hw : Works m n lam 4) : m ≤ 2 * lam := by
  obtain ⟨D, hD⟩ := works_leave h hw
  have hlower (i : Fin m) : 3 ≤ groupEdges D i := by
    have hb := group_edges_lower hD h i
    have hr := group_edges_residue hD h.2.2.1 i
    norm_num at hr
    omega
  have hb := new_edge_budget hD
  have h3 := sum_edges_lower hlower
  norm_num [Nat.choose] at hb
  omega

/-- The first possible index-one size in the residue-one band. -/
theorem index_one_extra_ge_add_one (h : OpenClass m n 1) (hw : Works m n 1 s) :
    m + 1 ≤ s := by
  have := works_group_count_budget h hw
  simp only [one_mul] at this
  have := h.1
  omega

/-- For m ≡ 3 and m ≥ 9, neither m+1 nor m+3 can work at index one. -/
theorem index_one_mod_three_extra_ge_add_seven (h : OpenClass m n 1)
    (hm : m % 6 = 3) (hm9 : 9 ≤ m) (hw : Works m n 1 s) : m + 7 ≤ s := by
  obtain ⟨D, hD⟩ := works_leave h hw
  have hfirst := index_one_extra_ge_add_one h hw
  have hr := (works_extra_residues h hw).1 hm
  by_contra hlt
  have hsmall : s = m + 1 ∨ s = m + 3 := by omega
  have h2s : 2 * (s / 2) = s := by have := works_even_extra h hw; omega
  have hb := new_edge_budget hD
  simp only [one_mul] at hb
  have budget (k : ℕ) (hk : ∀ i, k ≤ groupEdges D i) : m * (2 * k) ≤ s * (s - 1) := by
    rw [show m * (2 * k) = 2 * (m * k) by ring, ← twice_choose]
    exact Nat.mul_le_mul_left 2 ((sum_edges_lower hk).trans hb)
  rcases hsmall with hs | hs
  · have low (i : Fin m) : s / 2 + 1 ≤ groupEdges D i := by
      have hi := group_edges_lower hD h i
      have hg := group_edges_residue hD h.2.2.1 i
      have hmod : s % 3 = 1 := by omega
      rw [hmod] at hg
      norm_num at hg
      omega
    have ht := budget (s / 2 + 1) low
    rw [show 2 * (s / 2 + 1) = s + 2 by omega, hs, show m + 1 - 1 = m by omega] at ht
    nlinarith
  · have low (i : Fin m) : s / 2 + 2 ≤ groupEdges D i := by
      have hi := group_edges_lower hD h i
      have hg := group_edges_residue hD h.2.2.1 i
      have hmod : s % 3 = 0 := by omega
      rw [hmod] at hg
      norm_num at hg
      omega
    have ht := budget (s / 2 + 2) low
    rw [show 2 * (s / 2 + 2) = s + 4 by omega, hs, show m + 3 - 1 = m + 2 by omega] at ht
    nlinarith

theorem works_polynomial_nonneg (h : OpenClass m n lam) (hw : Works m n lam s) :
    0 ≤ extraPolynomial m n s := by
  obtain ⟨D, hD⟩ := works_leave h hw
  obtain ⟨_, _, hn, hl⟩ := h
  exact extra_polynomial_nonneg_of_leave hD (by omega) (by omega)

theorem extra_polynomial_neg_between {m n a b z : ℤ} (ha : a ≤ z) (hb : z ≤ b)
    (hfa : extraPolynomial m n a < 0) (hfb : extraPolynomial m n b < 0) :
    extraPolynomial m n z < 0 := by
  by_cases hae : a = z
  · rwa [← hae]
  have hmul : (b-a) * extraPolynomial m n z =
      (b-z) * extraPolynomial m n a + (z-a) * extraPolynomial m n b -
      (b-a) * (z-a) * (b-z) := by unfold extraPolynomial; ring
  have hp : 0 < z - a := by omega
  have hq : 0 ≤ b - z := by omega
  have ht : 0 < b - a := by omega
  by_contra hn
  have h1 := mul_nonneg ht.le (show 0 ≤ extraPolynomial m n z by omega)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hq hfa.le
  have h3 := mul_neg_of_pos_of_neg hp hfb
  have h4 := mul_nonneg (mul_nonneg ht.le hp.le) hq
  omega

theorem extra_polynomial_upper_endpoint (m n : ℤ) :
    extraPolynomial m n ((m - 1) * n) = n * (n + 1 - 2 * m) := by
  unfold extraPolynomial
  ring

private theorem upper_endpoint_ge_of_lt (h : OpenClass m n lam) (hw : Works m n lam s)
    (hs : s < (m - 1) * n + 2) : (s : ℤ) ≤ ((m : ℤ) - 1) * n := by
  have hm1 : 1 ≤ m := by have := h.1; omega
  have he : ((m - 1) * n) % 2 = 0 := by
    have hm := h.2.1
    rw [Nat.mul_mod, show (m - 1) % 2 = 0 by omega, zero_mul]
    rfl
  have hev := works_even_extra h hw
  have hn : s ≤ (m - 1) * n := by omega
  have hz : (s : ℤ) ≤ ↑((m - 1) * n) := by exact_mod_cast hn
  simpa [Nat.cast_sub hm1] using hz

private theorem works_ge_of_negative_endpoints (h : OpenClass m n lam) (hw : Works m n lam s)
    {a : ℤ} (ha : a ≤ (s : ℤ)) (hf : extraPolynomial m n a < 0)
    (hnm : (n : ℤ) + 1 < 2 * m) : (m - 1) * n + 2 ≤ s := by
  by_contra hlt
  have hr := upper_endpoint_ge_of_lt h hw (by omega)
  have hupper : extraPolynomial (m : ℤ) (n : ℤ) (((m : ℤ) - 1) * n) < 0 := by
    rw [extra_polynomial_upper_endpoint]
    exact mul_neg_of_pos_of_neg (by have := h.2.2.1; omega) (by omega)
  have hbad := extra_polynomial_neg_between ha hr hf hupper
  exact (not_lt_of_ge (works_polynomial_nonneg h hw)) hbad

/-- The lower bound in the index-one, small-n, residue-one band. -/
theorem index_one_small_mod_one_lower (h : OpenClass m n 1)
    (hn : n ≤ m) (hw : Works m n 1 s) : (m - 1) * n + 2 ≤ s := by
  have hs := index_one_extra_ge_add_one h hw
  have hf : extraPolynomial (m : ℤ) (n : ℤ) ((m : ℤ) + 1) = m * (n - 1) * (n - m - 1) := by
    unfold extraPolynomial
    ring
  have hm3 := h.1
  have hn5 := h.2.2.1
  apply works_ge_of_negative_endpoints h hw (a := (m : ℤ) + 1) (by omega) _ (by omega)
  rw [hf]
  exact mul_neg_of_pos_of_neg (mul_pos (by omega) (by omega)) (by omega)

/-- The lower bound in the index-one, small-n, residue-three band. -/
theorem index_one_small_mod_three_lower (h : OpenClass m n 1) (hm : m % 6 = 3)
    (hm9 : 9 ≤ m) (hn : n ≤ m + 2) (hw : Works m n 1 s) : (m - 1) * n + 2 ≤ s := by
  have hs := index_one_mod_three_extra_ge_add_seven h hm hm9 hw
  have hn5 := h.2.2.1
  apply works_ge_of_negative_endpoints h hw (a := (m : ℤ) + 7) (by omega) _ (by omega)
  have hp : 5 * ((m : ℤ) + 3) ≤ (n : ℤ) * ((m : ℤ) + 8 - n) := by
    have hh : 0 ≤ ((n : ℤ) - 5) * ((m : ℤ) + 3 - n) := mul_nonneg (by omega) (by omega)
    linarith only [hh, show (n : ℤ) * (m + 8 - n) - 5 * (m + 3) =
      (n - 5) * (m + 3 - n) by ring]
  calc
    extraPolynomial (m : ℤ) n (m + 7) = (m + 7) * (m + 6) - m * (n * (m + 8 - n)) := by
      unfold extraPolynomial; ring
    _ ≤ (m + 7) * (m + 6) - m * (5 * (m + 3)) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hp (by positivity)) _
    _ = -((m - 9) * (4 * m + 38)) - 300 := by ring
    _ < 0 := by
      have hh : 0 ≤ ((m : ℤ) - 9) * (4 * m + 38) := mul_nonneg (by omega) (by positivity)
      omega

/-- For five-point groups with `m≥7`, if neither two nor four can work, the universal upper
endpoint is necessary. -/
theorem five_points_lower (h : OpenClass m 5 lam) (hm7 : 7 ≤ m)
    (h2 : ¬ TwoPointCondition m lam) (h4 : ¬ m ≤ 2 * lam) (hw : Works m 5 lam s) :
    (m - 1) * 5 + 2 ≤ s := by
  have hsz : s ≠ 0 := by rintro rfl; exact not_works_zero h hw
  have hs2 : s ≠ 2 := by rintro rfl; exact h2 (two_point_necessary h hw)
  have hs4 : s ≠ 4 := by rintro rfl; exact h4 (four_point_necessary h hw)
  have hr := works_extra_residues h hw
  rcases h.2.1 with hm | hm
  · have he := hr.2 hm
    apply works_ge_of_negative_endpoints h hw (a := 8) (by omega) _ (by omega)
    unfold extraPolynomial
    norm_num
    omega
  · have he := hr.1 hm
    apply works_ge_of_negative_endpoints h hw (a := 6) (by omega) _ (by omega)
    unfold extraPolynomial
    norm_num
    omega

#print axioms works_even_extra
#print axioms works_extra_residues
#print axioms not_works_zero
#print axioms works_group_count_budget
#print axioms group_edges_residue
#print axioms two_point_necessary
#print axioms four_point_necessary
#print axioms index_one_extra_ge_add_one
#print axioms index_one_mod_three_extra_ge_add_seven
#print axioms works_polynomial_nonneg
#print axioms extra_polynomial_neg_between
#print axioms index_one_small_mod_one_lower
#print axioms index_one_small_mod_three_lower
#print axioms five_points_lower

end SarvateZhang
