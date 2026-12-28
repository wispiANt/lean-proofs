module

public import FixedProof.Corner.Defs

@[expose] public section

/-! Exact facts about the real binomial coefficient `gb`, masses, and the two sections of a template. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

theorem gb_nat (N j : ℕ) : gb N j = N.choose j := by
  unfold gb
  by_cases h : j ≤ N
  · have e : ((N:ℝ) - j + 1) = ((N - j : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub h]
    rw [e, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Nat.cast_choose ℝ h]
  · have e : ((N:ℝ) - j + 1) = -((j - N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem gb_pred (N : ℕ) (y : ℝ) : gb N y = gb (N + 1) y * (1 - y / (N + 1)) := by
  unfold gb
  have h1 : Real.Gamma ((N + 1 : ℕ) + 1) = (N + 1) * Real.Gamma (N + 1) := by
    push_cast; exact Real.Gamma_add_one (by positivity)
  have hN : (N:ℝ) + 1 ≠ 0 := by positivity
  rw [h1]
  by_cases hy : (N:ℝ) - y + 1 = 0
  · have e : (1:ℝ) - y / (N + 1) = 0 := by rw [sub_eq_zero, eq_div_iff hN]; linarith
    rw [e, hy, Real.Gamma_zero]; simp
  · have h2 : Real.Gamma ((N + 1 : ℕ) - y + 1) = (N - y + 1) * Real.Gamma (N - y + 1) := by
      rw [← Real.Gamma_add_one hy]; push_cast; ring_nf
    have e : (1:ℝ) - y / (N + 1) = (N - y + 1) / (N + 1) := by field_simp; ring
    rw [h2, e]
    by_cases h3 : Real.Gamma (y + 1) = 0
    · simp [h3]
    by_cases h4 : Real.Gamma (N - y + 1) = 0
    · simp [h4]
    field_simp

theorem gb_pred' (N : ℕ) (y : ℝ) : gb N (y - 1) = gb (N + 1) y * (y / (N + 1)) := by
  unfold gb
  have h1 : Real.Gamma ((N + 1 : ℕ) + 1) = (N + 1) * Real.Gamma (N + 1) := by
    push_cast; exact Real.Gamma_add_one (by positivity)
  have hN : (N:ℝ) + 1 ≠ 0 := by positivity
  rw [h1, show y - 1 + 1 = y by ring, show (N:ℝ) - (y - 1) + 1 = (N + 1 : ℕ) - y + 1 by push_cast; ring]
  by_cases hy : y = 0
  · simp [hy, Real.Gamma_zero]
  · rw [Real.Gamma_add_one hy]
    by_cases h3 : Real.Gamma y = 0
    · simp [h3]
    push_cast
    by_cases h4 : Real.Gamma ((N:ℝ) + 1 - y + 1) = 0
    · simp [h4]
    field_simp

/-! ### Sequences of proportions -/

theorem prop_nonneg (s : ℕ) (T : Finset (Finset ℕ)) (j : ℕ) : 0 ≤ prop s T j := by unfold prop; positivity

theorem prop_le_one {s : ℕ} {T : Finset (Finset ℕ)} (hT : T ⊆ (range s).powerset) (j : ℕ) : prop s T j ≤ 1 := by
  unfold prop
  refine div_le_one_of_le₀ (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have : T.filter (fun I => I.card = j) ⊆ (range s).powersetCard j := fun I hI =>
    mem_powersetCard.mpr ⟨mem_powerset.mp (hT (mem_filter.mp hI).1), (mem_filter.mp hI).2⟩
  have := card_le_card this
  rwa [card_powersetCard, card_range] at this

theorem prop_mono {s : ℕ} {T T' : Finset (Finset ℕ)} (h : T ⊆ T') (j : ℕ) : prop s T j ≤ prop s T' j := by
  unfold prop
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))) (Nat.cast_nonneg _)

theorem prop_zero {s : ℕ} {T : Finset (Finset ℕ)} {j : ℕ} (h : ∀ I ∈ T, I.card ≠ j) : prop s T j = 0 := by
  unfold prop
  rw [filter_eq_empty_iff.mpr (fun I hI => h I hI)]; simp

theorem prop_card {s : ℕ} {T : Finset (Finset ℕ)} (hT : T ⊆ (range s).powerset) (j : ℕ) :
    (s.choose j : ℝ) * prop s T j = (T.filter fun I => I.card = j).card := by
  unfold prop
  by_cases h : j ≤ s
  · have : (s.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    field_simp
  · have e : T.filter (fun I => I.card = j) = ∅ := filter_eq_empty_iff.mpr fun I hI h2 => h (by
      have := card_le_card (mem_powerset.mp (hT hI)); rw [card_range] at this; omega)
    rw [Nat.choose_eq_zero_of_lt (by omega), e]; simp

theorem minus_sub (s : ℕ) (T : Finset (Finset ℕ)) : minus s T ⊆ (range s).powerset := filter_subset _ _
theorem plus_sub (s : ℕ) (T : Finset (Finset ℕ)) : plus s T ⊆ (range s).powerset := filter_subset _ _

theorem plus_minus {s : ℕ} {T : Finset (Finset ℕ)} (hd : DomC (s + 1) T) (hT : T ⊆ (range (s + 1)).powerset) :
    plus s T ⊆ minus s T := fun J hJ => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hJ
  exact mem_filter.mpr ⟨h1, hd.sub hT h2 (subset_insert _ _)⟩

/-- replacing an element by the last label -/
theorem last_swap {s : ℕ} {T : Finset (Finset ℕ)} (hd : DomC (s + 1) T) {I : Finset ℕ} (hI : I ∈ minus s T) {x : ℕ}
    (hx : x ∈ I) : I.erase x ∈ plus s T := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hI
  have h1 := mem_powerset.mp h1
  have hE : I.erase x ⊆ range s := (erase_subset _ _).trans h1
  have hs : s ∉ I := fun h => by have := mem_range.mp (h1 h); omega
  refine mem_filter.mpr ⟨mem_powerset.mpr hE, hd I h2 _ ?_ fun j hj => ?_⟩
  · exact insert_subset (mem_range.mpr (by omega)) (hE.trans (range_subset_range.mpr (by omega)))
  · unfold sz
    rcases Nat.lt_or_ge j (s + 1) with h | h
    · refine card_le_card fun z hz => ?_
      obtain ⟨h3, h4⟩ := mem_inter.mp hz
      rcases mem_insert.mp h3 with rfl | h5
      · have := mem_range.mp h4; omega
      · exact mem_inter.mpr ⟨mem_of_mem_erase h5, h4⟩
    · obtain rfl : j = s + 1 := by omega
      have h3 : I ⊆ range (s + 1) := h1.trans (range_subset_range.mpr (by omega))
      rw [inter_eq_left.mpr h3, inter_eq_left.mpr (insert_subset (mem_range.mpr (by omega))
        (hE.trans (range_subset_range.mpr (by omega)))), card_insert_of_notMem (fun h => hs (mem_of_mem_erase h)),
        card_erase_add_one hx]

theorem uv_count {s j : ℕ} {T : Finset (Finset ℕ)} (hd : DomC (s + 1) T) :
    ((minus s T).filter fun I => I.card = j + 1).card * (j + 1) ≤ ((plus s T).filter fun I => I.card = j).card * (s - j) := by
  classical
  refine card_mul_le_card_mul (fun I J => J ⊆ I) (fun I hI => ?_) fun J hJ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hI
    rw [← h2, ← card_image_of_injOn (f := fun x => I.erase x) (s := I) fun x hx y hy h => by
      by_contra hne
      have : y ∈ I.erase x := mem_erase.mpr ⟨fun e => hne e.symm, hy⟩
      beta_reduce at h
      rw [h] at this; exact notMem_erase _ _ this]
    refine card_le_card fun J hJ => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hJ
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨last_swap hd h1 hx, by rw [card_erase_of_mem hx]; omega⟩, erase_subset _ _⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hJ
    have hJs := mem_powerset.mp (plus_sub _ _ h1)
    have h3 : (range s \ J).card = s - j := by rw [card_sdiff_of_subset hJs, card_range, h2]
    rw [← h3, ← card_image_of_injOn (f := fun x => insert x J) (s := range s \ J) fun x hx y hy h => by
      have hx := (mem_sdiff.mp hx).2; have hy := (mem_sdiff.mp hy).2
      beta_reduce at h
      have : x ∈ insert y J := h ▸ mem_insert_self _ _
      exact (mem_insert.mp this).resolve_right hx]
    refine card_le_card fun I hI => ?_
    obtain ⟨h4, h5⟩ := mem_filter.mp hI
    obtain ⟨h6, h7⟩ := mem_filter.mp h4
    have hIs := mem_powerset.mp (minus_sub _ _ h6)
    obtain ⟨x, hx⟩ : ∃ x, I \ J = {x} := card_eq_one.mp (by rw [card_sdiff_of_subset h5]; omega)
    have hx' : x ∈ I \ J := by rw [hx]; exact mem_singleton_self _
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hIs (mem_sdiff.mp hx').1, (mem_sdiff.mp hx').2⟩, ?_⟩
    rw [insert_eq, ← hx, sdiff_union_of_subset h5]

theorem row_seq {t s : ℕ} {S : Fin r → Finset (Finset ℕ)} (hS : Tm t (s + 1) S) (i : Fin r) (j : ℕ) :
    0 ≤ prop s (minus s (S i)) j ∧ prop s (minus s (S i)) j ≤ 1 ∧ 0 ≤ prop s (plus s (S i)) j ∧
    prop s (plus s (S i)) j ≤ prop s (minus s (S i)) j ∧
    prop s (minus s (S i)) (j + 1) ≤ prop s (plus s (S i)) j := by
  refine ⟨prop_nonneg _ _ _, prop_le_one (minus_sub _ _) _, prop_nonneg _ _ _,
    prop_mono (plus_minus (hS.dom i) (hS.sub i)) _, ?_⟩
  by_cases hj : j + 1 ≤ s
  · have h1 := uv_count (j := j) (hS.dom i)
    unfold prop
    have c1 : (0:ℝ) < s.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
    have c2 : (0:ℝ) < s.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ s)
    have c3 : (s.choose (j + 1) : ℝ) * (j + 1) = s.choose j * ((s - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq s j
    have h1' : (((minus s (S i)).filter fun I => I.card = j + 1).card : ℝ) * (j + 1) ≤
        ((plus s (S i)).filter fun I => I.card = j).card * ((s - j : ℕ) : ℝ) := by exact_mod_cast h1
    have hsj : (0:ℝ) < ((s - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - j)
    rw [div_le_div_iff₀ c1 c2]
    refine le_of_mul_le_mul_right ?_ hsj
    calc _ = (((minus s (S i)).filter fun I => I.card = j + 1).card : ℝ) * (s.choose j * ((s - j : ℕ) : ℝ)) := by ring
      _ = ((((minus s (S i)).filter fun I => I.card = j + 1).card : ℝ) * (j + 1)) * s.choose (j + 1) := by rw [← c3]; ring
      _ ≤ (((plus s (S i)).filter fun I => I.card = j).card * ((s - j : ℕ) : ℝ)) * s.choose (j + 1) := by gcongr
      _ = _ := by ring
  · have : prop s (minus s (S i)) (j + 1) = 0 := by
      unfold prop; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]; exact prop_nonneg _ _ _

/-! ### Masses -/

theorem sum_rank {s : ℕ} {T : Finset (Finset ℕ)} (hT : T ⊆ (range s).powerset) (f : ℕ → ℝ) :
    ∑ I ∈ T, f I.card = ∑ j ∈ range (s + 1), (s.choose j : ℝ) * prop s T j * f j := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (s + 1)) fun I hI => by
    have := card_le_card (mem_powerset.mp (hT hI)); rw [card_range] at this; exact mem_range.mpr (by omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [prop_card hT, sum_congr rfl (g := fun _ => f j) fun I hI => by rw [(mem_filter.mp hI).2], sum_const, nsmul_eq_mul]

theorem mass_eq (P : Dat r) (m : ℕ) (D : ℝ) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset) :
    P.mass m D T = ∑ j ∈ range (m + 1), P.W m D j * prop m T j := by
  unfold Dat.mass Dat.W
  rw [sum_rank hT fun j => gb (P.n - m) (D - j)]
  exact sum_congr rfl fun j _ => by rw [gb_nat]; ring

theorem sum_sections {s : ℕ} {T : Finset (Finset ℕ)} (hT : T ⊆ (range (s + 1)).powerset) (f : ℕ → ℝ) :
    ∑ I ∈ T, f I.card = ∑ I ∈ minus s T, f I.card + ∑ I ∈ plus s T, f (I.card + 1) := by
  classical
  rw [← sum_filter_not_add_sum_filter T (fun I => s ∈ I)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext I; simp only [minus, mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz => ?_, h1⟩
      have := mem_range.mp (mem_powerset.mp (hT h1) hz)
      have : z ≠ s := fun e => h2 (e ▸ hz)
      exact mem_range.mpr (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => by have := mem_range.mp (h1 h); omega⟩
  · symm
    have hs : ∀ I ∈ plus s T, s ∉ I := fun I hI h => by
      have := mem_range.mp (mem_powerset.mp (plus_sub _ _ hI) h); omega
    refine sum_bij' (fun I _ => insert s I) (fun I _ => I.erase s) ?_ ?_ ?_ ?_ ?_
    · intro I hI; exact mem_filter.mpr ⟨(mem_filter.mp hI).2, mem_insert_self _ _⟩
    · intro I hI
      obtain ⟨h1, h2⟩ := mem_filter.mp hI
      refine mem_filter.mpr ⟨mem_powerset.mpr fun z hz => ?_, by rwa [insert_erase h2]⟩
      have := mem_range.mp (mem_powerset.mp (hT h1) (mem_of_mem_erase hz))
      have := ne_of_mem_erase hz
      exact mem_range.mpr (by omega)
    · intro I hI; exact erase_insert (hs I hI)
    · intro I hI; exact insert_erase (mem_filter.mp hI).2
    · intro I hI; rw [card_insert_of_notMem (hs I hI)]

theorem mass_succ (P : Dat r) {s : ℕ} (hs : s < P.n) (D : ℝ) {S : Fin r → Finset (Finset ℕ)} (hS : Tm P.t (s + 1) S)
    (i : Fin r) : P.mass (s + 1) D (S i) = ∑ j ∈ range (s + 1), P.W s D j *
      ((1 - (D - j) / (P.n - s)) * prop s (minus s (S i)) j + (D - j) / (P.n - s) * prop s (plus s (S i)) j) := by
  unfold Dat.mass
  rw [sum_sections (hS.sub i) fun j => gb (P.n - (s + 1)) (D - j), sum_rank (minus_sub _ _) fun j => gb (P.n - (s + 1)) (D - j),
    sum_rank (plus_sub _ _) fun j => gb (P.n - (s + 1)) (D - (j + 1 : ℕ)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨N, hN⟩ : ∃ N, P.n - s = N + 1 := ⟨P.n - s - 1, by omega⟩
  have hN' : ((P.n:ℝ) - s) = N + 1 := by rw [← Nat.cast_sub hs.le, hN]; push_cast; ring
  unfold Dat.W
  rw [show P.n - (s + 1) = N by omega, hN, hN', gb_nat, gb_pred N, show D - ((j + 1 : ℕ):ℝ) = (D - j) - 1 by push_cast; ring,
    gb_pred']
  ring

theorem child_tm (P : Dat r) (κ : ℝ) {x : Nd r} (hx : P.Ok x) (i : Fin r) :
    Tm P.t (P.child κ x i).m (P.child κ x i).S := by
  obtain ⟨m, D, S⟩ := x
  have h1 : 1 ≤ m := hx.m1
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  exact Tm.step hx.tm i

theorem pr_sum (P : Dat r) (x : Nd r) : ∑ i, P.pr x i = 1 := by
  have h0 : (r:ℝ) ≠ 0 := by have := P.r3; exact_mod_cast (by omega : r ≠ 0)
  unfold Dat.pr
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

end Corner
