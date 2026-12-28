module

public import FixedProof.Greedy.Lemma32B

@[expose] public section

/-! Lemma 32: Lemma 31 with one designated label. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}
open Test (pos kap)

theorem repN_cases (t u : ℕ) (rep : Finset ℕ) (i : ℕ) : repN t u rep i = if i ∈ rep then u + t - 1 else 0 := rfl

namespace Test
variable (f : Test n m d K ((r - 1) * L) L) (s : Frame r n t u d m K L)
include s

/-- the mean of a power of the cutoff of a row, if the inside label `x` is a hole: the value at a position that the row never meets -/
theorem row_in {x : Fin n} (hx : x.val < m) {D : ℕ} (hD : D ≤ u + t - 1) (φ : ℝ → ℝ) :
    ∀ z ∈ holes n m t, pt m (fun σ => φ (f.rowCut D σ)) x z = pt m (fun σ => φ (f.cut σ)) x z ∧ Never n m d K L r (inside n m) z := by
  intro z hz
  have hz : m < z.val + t ∧ z.val < m := by simpa [holes] using hz
  obtain ⟨τ, h1, h2, h3⟩ := f.exists_row s hD
  have e : τ z = z := Fin.ext (by rw [h2, ite_eq_left hz.2])
  refine ⟨?_, never_in s ?_ hz.2⟩
  · nth_rw 1 [← e]; simp only [h3]; exact pt_turn h1 (fun σ => φ (f.cut σ)) x z
  · have := s.B5; have := s.LB; have := s.hm; have := s.hr
    have : 3 * K ≤ r * K := by gcongr
    omega

/-- the same if the outside label `x` is a repeat -/
theorem row_out {D : ℕ} (x : Fin n) (hD : D = u + t - 1 ∨ D = 0) (φ : ℝ → ℝ) :
    ∀ z ∈ reps n (u + t - 1), ∃ z', pt m (fun σ => φ (f.rowCut D σ)) x z = pt m (fun σ => φ (f.cut σ)) x z' ∧
      if D = 0 then Never n m d K L r (inside n m)ᶜ z' else Always n m d K L r (inside n m)ᶜ z' := by
  intro z hz
  have hz : n - (u + t - 1) ≤ z.val := by simpa [reps] using hz
  obtain ⟨τ, h1, h2, h3⟩ := f.exists_row s (show D ≤ u + t - 1 by omega)
  obtain ⟨z', rfl⟩ := τ.surjective z
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.N3'; have b5 := s.mn; have b6 := z'.2; have b7 := s.N3; have b8 := s.ht
  refine ⟨z', ?_, ?_⟩
  · simp only [h3]; exact pt_turn h1 (fun σ => φ (f.cut σ)) x z'
  rw [h2] at hz
  split
  · rename_i h; refine never_out s ?_; split_ifs at hz <;> omega
  · rename_i h; have hD : D = u + t - 1 := by omega
    refine always_out s ?_ ?_ <;> split_ifs at hz <;> omega

/-- Lemma 31 with the inside label `x` as a hole -/
theorem greedy_in (h2t : 2 ≤ t) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) {S Q ε : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (hmom : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ Q * S ^ 4) {x : Fin n} (hx : x.val < m)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else gx n m t u x H R) (fun _ => 1) ≤ ε) :
    r * avg n m (fun σ => (f.cut σ : ℝ)) - r * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, ((pos n m d K (inside n m) l).card : ℝ) / m * f.al (inside n m) x l ≤
      2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * (5 * r * Q))) ^ 2 * S ^ 2 / m + r * L * ε := by
  have hmn := s.mln
  have hI : IsSide n m (inside n m) := .inl rfl
  have hx' := mem_inside.mpr hx
  have htm : t ≤ m := by have := s.hm; omega
  have c := card_holes (n := n) (m := m) (t := t) (by omega) hmn s.ht
  have c0 : 0 < (holes n m t).card := by omega
  have hD : ∀ i, repN t u rep i ≤ u + t - 1 := fun i => by rw [repN_cases]; split <;> omega
  have g1 : dmean n m t u (gx n m t u x) (fun _ => 1) = 1 := by
    rw [dmean_in hx, ← c]
    refine mean_const c0 fun z hz => ?_
    have := pt_one hI hx' (f.row_in s hx (le_refl _) id z hz).2.1
    rwa [card_inside hmn] at this
  have key := f.greedy s hrep hrep2 (gx_nonneg x) g1.le hS (Q := 5 * r * Q) (by positivity) (fun i _ => by
    rw [dmean_in hx, ← c]
    refine mean_le c0 fun z hz => ?_
    obtain ⟨q1, q2⟩ := f.row_in s hx (hD i) (· ^ 4) z hz
    rw [q1]
    have := f.pt4 s hI hx' (.inl q2)
    rw [card_inside hmn] at this
    refine this.trans ((mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq (by ring))) hε
  refine le_trans (le_of_eq ?_) key
  have row : ∀ i ∈ range r, dmean n m t u (gx n m t u x) (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) = avg n m (fun σ => (f.cut σ : ℝ)) -
      ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, ((pos n m d K (inside n m) l).card : ℝ) / m * f.al (inside n m) x l := fun i _ => by
    rw [dmean_in hx, ← c]
    refine mean_const c0 fun z hz => ?_
    obtain ⟨q1, q2⟩ := f.row_in s hx (hD i) id z hz
    simp only [id] at q1
    rw [q1]
    have := f.pt_cut s hI hx' q2.1
    rw [card_inside hmn] at this
    rw [this, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun l hl => by rw [ite_eq_right (q2.2 l hl)]; ring
  rw [sum_congr rfl row, sum_const, card_range, nsmul_eq_mul]; ring

/-- Lemma 31 with the outside label `x` as a repeat -/
theorem greedy_out (h2t : 2 ≤ t) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) {S Q ε : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (hmom : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ Q * S ^ 4) {x : Fin n} (hx : ¬ x.val < m)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else gx n m t u x H R) (fun _ => 1) ≤ ε) :
    r * avg n m (fun σ => (f.cut σ : ℝ)) + ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L,
        (2 - r * (((pos n m d K (inside n m)ᶜ l).card : ℝ) / (n - m : ℕ))) * f.al (inside n m)ᶜ x l ≤
      2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * (5 * r * Q))) ^ 2 * S ^ 2 / m + r * L * ε := by
  have hmn := s.mln
  have hI : IsSide n m (inside n m)ᶜ := .inr rfl
  have hx' : x ∈ (inside n m)ᶜ := mem_compl.mpr (mt mem_inside.mp hx)
  have c := card_reps (n := n) (D := u + t - 1) (by have := s.mn; omega)
  have c0 : 0 < (reps n (u + t - 1)).card := by omega
  have hD : ∀ i, repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := fun i => by rw [repN_cases]; split <;> simp
  have g1 : dmean n m t u (gx n m t u x) (fun _ => 1) = 1 := by
    rw [dmean_out hx]; nth_rw 1 [← c]
    refine mean_const c0 fun z hz => ?_
    have hz : n - (u + t - 1) ≤ z.val := by simpa [reps] using hz
    have := pt_one hI hx' (z := z) (by rw [mem_compl, mem_inside]; have := s.mn; omega)
    rwa [card_out hmn] at this
  have key := f.greedy s hrep hrep2 (gx_nonneg x) g1.le hS (Q := 5 * r * Q) (by positivity) (fun i _ => by
    rw [dmean_out hx]; nth_rw 1 [← c]
    refine mean_le c0 fun z hz => ?_
    obtain ⟨z', q1, q2⟩ := f.row_out s x (hD i) (· ^ 4) z hz
    rw [q1]
    have := f.pt4 s hI hx' (z := z') (by split at q2 <;> [exact .inl q2; exact .inr q2])
    rw [card_out hmn] at this
    refine this.trans ((mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq (by ring))) hε
  refine le_trans (le_of_eq ?_) key
  have row : ∀ i ∈ range r, dmean n m t u (gx n m t u x) (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) = avg n m (fun σ => (f.cut σ : ℝ)) +
      ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, ((if i ∈ rep then 1 else 0) - ((pos n m d K (inside n m)ᶜ l).card : ℝ) / (n - m : ℕ)) * f.al (inside n m)ᶜ x l := fun i _ => by
    rw [dmean_out hx]; nth_rw 1 [← c]
    refine mean_const c0 fun z hz => ?_
    obtain ⟨z', q1, q2⟩ := f.row_out s x (hD i) id z hz
    simp only [id] at q1
    rw [q1]
    have mem : ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), z' ∈ pos n m d K (inside n m)ᶜ l ↔ i ∈ rep := fun l hl => by
      rw [repN_cases] at q2
      by_cases h : i ∈ rep
      · rw [ite_eq_left h, ite_eq_right (by omega)] at q2; exact iff_of_true (q2.2 l hl) h
      · rw [ite_eq_right h, ite_eq_left rfl] at q2; exact iff_of_false (q2.2 l hl) h
    have zI : z' ∈ (inside n m)ᶜ := by split at q2 <;> exact q2.1
    have := f.pt_cut s hI hx' zI
    rw [card_out hmn] at this
    rw [this]; congr 1
    exact sum_congr rfl fun l hl => by simp only [mem l hl]
  rw [sum_congr rfl row, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, sum_sub_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hrep, hrep2, sum_const, card_range, nsmul_eq_mul]
  norm_num

/-- **Lemma 32, upper bound.** -/
theorem label_le (x : Fin n) : yOf m (proj m (fun σ => (f.cut σ : ℝ)) (start n m d K)) x ≤
    1 + 25 * r ^ 2 * avg n m (fun σ => (f.cut σ : ℝ) ^ 2) / szOf n m x := by
  unfold yOf szOf
  by_cases hx : x.val < m
  · have := f.upper_aux s (.inl rfl) (mem_inside.mpr hx) (e := 1) (by norm_num) (by rw [one_mul]; exact f.sum_al s (mem_inside.mpr hx))
    rw [one_mul, card_inside s.mln] at this
    rwa [ite_eq_left hx, ite_eq_left hx]
  · have hx' : x ∈ (inside n m)ᶜ := mem_compl.mpr (mt mem_inside.mp hx)
    have := f.upper_aux s (.inr rfl) hx' (e := -1) (by norm_num) (by rw [neg_one_mul]; exact f.sum_al' s hx')
    rw [neg_one_mul, card_out s.mln] at this
    rwa [ite_eq_right hx, ite_eq_right hx]

/-- **Lemma 32, lower bound.** `ε` bounds the mass of the exceptional designations given that `x` is designated. -/
theorem le_label (h2t : 2 ≤ t) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) {S Q ε : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (hmom : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ Q * S ^ 4) (x : Fin n)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else gx n m t u x H R) (fun _ => 1) ≤ ε) :
    r * avg n m (fun σ => (f.cut σ : ℝ)) - (2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * (5 * r * Q))) ^ 2 * S ^ 2 / m + r * L * ε) -
        5 * r * ((dzOf m t u x + 1) * avg n m (fun σ => |(f.cut σ : ℝ)|) + 6 * r * avg n m (fun σ => (f.cut σ : ℝ) ^ 2)) / szOf n m x ≤
      yOf m (proj m (fun σ => (f.cut σ : ℝ)) (start n m d K)) x := by
  have hmn := s.mln
  have hK := s.B5; have hKd := s.Bd; have hr := s.hr; have hm := s.hm; have hN := s.hN; have b3 := s.LB; have b4 := s.N3'
  unfold yOf szOf dzOf
  by_cases hx : x.val < m
  · have g := f.greedy_in s h2t hrep hrep2 hS hQ hmom hx hε
    have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have := f.lower_aux s (.inl rfl) (mem_inside.mpr hx) (e := 1) (q := t) (by norm_num) (by positivity)
      (fun l => r * (((pos n m d K (inside n m) l).card : ℝ) / m)) fun l hl => by
        rw [mem_Ioc] at hl
        have c := s.card_in hl.1.le hl.2
        have c : ((pos n m d K (inside n m) l).card : ℝ) = K + l := by exact_mod_cast c
        have hm : (m : ℝ) = t + r * K := by exact_mod_cast hm
        rw [card_inside hmn, c, show (r : ℝ) * ((K + l) / m) - 1 = (r * l - t) / m by field_simp; rw [hm]; ring, abs_div, abs_of_pos m0]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r), abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)]
        linarith
    rw [one_mul, card_inside hmn] at this
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    simp only [mul_assoc (r : ℝ) (_ / _)] at this
    rw [← mul_sum] at this
    linarith
  · have hx' : x ∈ (inside n m)ᶜ := mem_compl.mpr (mt mem_inside.mp hx)
    have g := f.greedy_out s h2t hrep hrep2 hS hQ hmom hx hε
    have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast (by omega : 0 < n - m)
    have := f.lower_aux s (.inr rfl) hx' (e := -1) (q := t + u) (by norm_num) (by positivity)
      (fun l => -(2 - r * (((pos n m d K (inside n m)ᶜ l).card : ℝ) / (n - m : ℕ)))) fun l hl => by
        rw [mem_Ioc] at hl
        have c := s.card_ou hl.1.le hl.2
        have c : ((pos n m d K (inside n m)ᶜ l).card : ℝ) = d - K - l := by exact_mod_cast c
        have hN : ((n - m : ℕ) : ℝ) = r * (d - K) - (t + u) := by
          have : ((n - m : ℕ) : ℤ) = r * (d - K) - (t + u) := by omega
          exact_mod_cast this
        rw [card_out hmn, c, show -(2 - (r : ℝ) * ((d - K - l) / (n - m : ℕ))) - -1 = ((t + u) - r * l) / (n - m : ℕ) by
          field_simp; rw [hN]; ring, abs_div, abs_of_pos N0]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r), abs_of_nonneg (by positivity : (0 : ℝ) ≤ t + u)]
    rw [neg_one_mul, card_out hmn] at this
    rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
    push_cast
    simp only [neg_mul] at this
    rw [sum_neg_distrib] at this
    linarith

end Test
end Last
