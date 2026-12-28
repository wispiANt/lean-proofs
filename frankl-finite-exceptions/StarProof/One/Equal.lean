module

public import StarProof.One.Tangent

@[expose] public section

/-! Equality for `t = 1`: all families are the sets avoiding one common point. -/
open Finset
namespace One
open StarProofLastStretch
variable {n r d : ℕ} {D : Fin r → Finset ℕ → Prop}

/-- the members of `D` are the `d`-sets avoiding `v` -/
def Av (n d v : ℕ) (D : Finset ℕ → Prop) : Prop := ∀ A ⊆ range n, A.card = d → (D A ↔ v ∉ A)

theorem two_fail {c : Fin n → Fin r} {σ : Equiv.Perm (Fin n)} {i j : Fin r} (hij : i ≠ j)
    (hi : ¬ Hs n d (D i) (bl (univ.filter fun x => c x = i) σ))
    (hj : ¬ Hs n d (D j) (bl (univ.filter fun x => c x = j) σ)) :
    ∑ i, ch (Hs n d (D i)) (bl (univ.filter fun x => c x = i) σ) < (r:ℝ) - 1 := by
  classical
  have hji : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ i), ch_not hi, zero_add, ← add_sum_erase _ _ hji, ch_not hj, zero_add]
  refine (sum_le_card_nsmul _ _ 1 fun j _ => ch_le _).trans_lt ?_
  have h2 : 1 < (univ : Finset (Fin r)).card := one_lt_card.mpr ⟨i, mem_univ _, j, mem_univ _, hij⟩
  rw [card_univ, Fintype.card_fin] at h2
  rw [card_erase_of_mem hji, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast; linarith

theorem good_size (hd : 2 ≤ d) (hn0 : 0 < n) (hn : n < r * d) :
    ∃ e : Fin r → ℕ, ∑ i, e i = n ∧ (∀ i, e i ≤ d) ∧ ∃ j, 1 ≤ e j ∧ e j < d := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨e, h1, h2, h3⟩ := sizes hr hn.le
  refine ⟨e, h1, h2, ?_⟩
  by_cases h0 : n / r = 0
  · obtain ⟨j, hj⟩ : ∃ j, 0 < e j := by
      by_contra hh; push Not at hh
      have : ∑ i, e i = 0 := sum_eq_zero fun i _ => by have := hh i; omega
      omega
    exact ⟨j, hj, by have := (h3 j).2; omega⟩
  · have hlt : n / r < d := by rw [Nat.div_lt_iff_lt_mul hr, mul_comm]; exact hn
    obtain ⟨j, hj⟩ : ∃ j, e j ≤ n / r := by
      by_contra hh; push Not at hh
      have h4 : ∑ _i : Fin r, (n / r + 1) ≤ ∑ i, e i := sum_le_sum fun i _ => hh i
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, h1, mul_add] at h4
      have := Nat.div_add_mod n r
      have := Nat.mod_lt n hr
      omega
    exact ⟨j, by have := (h3 j).1; omega, by omega⟩

/-- some block size strictly between `0` and `d` is available -/
theorem stars_lt (hd : 2 ≤ d) (hdn : d < n) (hn : n < r * d) (tight : Tight n d D) (i : Fin r) : ∃ v < n, Av n d v (D i) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨e, h1, h2, j, h3, h4⟩ := good_size hd (by omega) hn
  have hs : ∑ k, e (k + (j - i)) = n := by rw [← h1]; exact Equiv.sum_comp (Equiv.addRight (j-i)) e
  obtain ⟨c, hc⟩ := exists_col (fun k => e (k + (j-i))) hs
  have h5 := (sharp (by omega) hdn tight hs (fun _ => h2 _) hc).1 i
  rw [add_sub_cancel] at h5
  obtain ⟨v, hv, h6⟩ := star_of_eq (V := range n) h3 h4 (by rw [card_range]; exact hdn) (hs_sh (D := D i))
    (by rw [card_range]; exact tight.density i) (by rw [card_range]; exact h5.le)
  exact ⟨v, mem_range.mp hv, h6⟩

theorem two_blocks {I J : Finset (Fin n)} (hIJ : Disjoint I J) {A B : Finset ℕ} (hA : A ⊆ range n)
    (hB : B ⊆ range n) (hAB : Disjoint A B) (h1 : A.card = I.card) (h2 : B.card = J.card) :
    ∃ σ, bl I σ = A ∧ bl J σ = B := by
  classical
  let eA : I ≃ A := Finset.equivOfCardEq h1.symm
  let eB : J ≃ B := Finset.equivOfCardEq h2.symm
  let f : Fin n → Fin n := fun x => if h : x ∈ I then ⟨eA ⟨x, h⟩, mem_range.mp (hA (eA ⟨x, h⟩).2)⟩
    else if h : x ∈ J then ⟨eB ⟨x, h⟩, mem_range.mp (hB (eB ⟨x, h⟩).2)⟩ else x
  have fI : ∀ x (h : x ∈ I), (f x : ℕ) = eA ⟨x, h⟩ := fun x h => by simp [f, h]
  have fJ : ∀ x (h : x ∈ J), (f x : ℕ) = eB ⟨x, h⟩ := fun x h => by
    have : x ∉ I := fun h' => disjoint_left.mp hIJ h' h
    simp [f, h, this]
  have hf : Set.InjOn f (I ∪ J : Finset (Fin n)) := by
    intro x hx y hy hxy
    have hxy : (f x : ℕ) = f y := congrArg _ hxy
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;> rcases mem_union.mp (mem_coe.mp hy) with hy | hy
    · rw [fI x hx, fI y hy] at hxy
      exact congrArg Subtype.val (eA.injective (Subtype.ext hxy))
    · rw [fI x hx, fJ y hy] at hxy
      exact absurd (hxy ▸ (eB ⟨y, hy⟩).2) (disjoint_left.mp hAB (eA ⟨x, hx⟩).2)
    · rw [fJ x hx, fI y hy] at hxy
      exact absurd (hxy ▸ (eA ⟨y, hy⟩).2) (disjoint_right.mp hAB (eB ⟨x, hx⟩).2)
    · rw [fJ x hx, fJ y hy] at hxy
      exact congrArg Subtype.val (eB.injective (Subtype.ext hxy))
  obtain ⟨σ, hσ⟩ := ext_perm hf
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by simp [bl, h1]), eq_of_subset_of_card_le ?_ (by simp [bl, h2])⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    change (σ x : ℕ) ∈ A
    rw [hσ x (mem_union_left _ hx), fI x hx]; exact (eA ⟨x, hx⟩).2
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    change (σ x : ℕ) ∈ B
    rw [hσ x (mem_union_right _ hx), fJ x hx]; exact (eB ⟨x, hx⟩).2

theorem hs_self {D : Finset ℕ → Prop} {A : Finset ℕ} (hA : A.card = d) (h : Hs n d D A) : D A := by
  obtain ⟨B, -, h2, h3, h4⟩ := h
  rwa [eq_of_subset_of_card_le h4 (by omega)]

/-- the case `n = r d`: the missing families are cross-intersecting -/
theorem stars_eq' (hd : 2 ≤ d) (hr : 3 ≤ r) (hn : n = r * d) (tight : Tight n d D) (i : Fin r) : ∃ v < n, Av n d v (D i) := by
  have hn3 : 3 * d ≤ n := by rw [hn]; exact Nat.mul_le_mul_right _ hr
  have h0 : ∑ _i : Fin r, d = n := by simp [hn]
  obtain ⟨c, hc⟩ := exists_col (fun _ => d) h0
  have hT := (sharp (by omega) (by omega) tight h0 (fun _ => le_rfl) hc).2
  obtain ⟨j, hj⟩ : ∃ j : Fin r, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h2 => by have := congrArg Fin.val h2; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h2 => h (congrArg Fin.val h2)⟩
  let g : Fin 2 → Fin r := ![i, j]
  let D' : Fin 2 → Finset ℕ → Prop := fun a A => ¬ D (g a) (range n \ A)
  have hC' : NoCover n (n-d) D' := by
    intro X hX hcov
    have h1 := fun a => (hX a).1
    have h2 : ∀ a, (range n \ X a).card = d := fun a => by
      rw [card_sdiff_of_subset (h1 a), card_range, (hX a).2.1]; omega
    have h3 : Disjoint (range n \ X 0) (range n \ X 1) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨a, -, ha⟩ := mem_biUnion.mp (hcov (mem_sdiff.mp hx).1)
      fin_cases a
      · exact (mem_sdiff.mp hx).2 ha
      · exact (mem_sdiff.mp hx').2 ha
    have h4 : Disjoint (univ.filter fun x => c x = i) (univ.filter fun x => c x = j) := by
      rw [disjoint_left]; intro x hx hx'
      exact hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
    obtain ⟨σ, s1, s2⟩ := two_blocks h4 sdiff_subset sdiff_subset h3 ((h2 0).trans (hc i).symm) ((h2 1).trans (hc j).symm)
    refine absurd (hT σ) (two_fail hj ?_ ?_).ne
    · rw [s1]; exact fun h => (hX 0).2.2 (hs_self (h2 0) h)
    · rw [s2]; exact fun h => (hX 1).2.2 (hs_self (h2 1) h)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD' : ∀ a, avg (range n) (n-d) (ch (D' a)) = 1 - ((n-d:ℕ):ℝ)/n := by
    intro a
    have h1 : avg (range n) (n-d) (ch (D' a)) = avg (range n) (n-d) (fun A => (fun B => 1 - ch (D (g a)) B) (range n \ A)) := by
      refine avg_congr fun A _ _ => ?_
      change ch (D' a) A = 1 - ch (D (g a)) (range n \ A)
      by_cases h : D (g a) (range n \ A)
      · rw [ch_not (fun h' => h' h), ch_of h, sub_self]
      · rw [ch_of (show D' a A from h), ch_not h, sub_zero]
    rw [h1, avg_compl (F := fun B => 1 - ch (D (g a)) B) (by rw [card_range]; omega), card_range, show n - (n-d) = d by omega, avg_sub,
      avg_const (by rw [card_range]; omega), tight.density, Nat.cast_sub (by omega)]
    field_simp
  obtain ⟨v, hv, h5⟩ := stars_lt (by omega) (by omega) (by omega) ⟨hC', hD'⟩ 0
  refine ⟨v, hv, fun A hA hAc => ?_⟩
  have h6 := h5 (range n \ A) sdiff_subset (by rw [card_sdiff_of_subset hA, card_range, hAc])
  have e : range n \ (range n \ A) = A := by rw [sdiff_sdiff_right_self]; exact inf_eq_right.mpr hA
  change (¬ D i (range n \ (range n \ A))) ↔ _ at h6
  rw [e] at h6
  have h7 : v ∈ range n \ A ↔ v ∉ A := by rw [mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr hv, h⟩⟩
  rw [h7] at h6
  tauto

theorem sizes2 (hd : 1 ≤ d) (hn2 : 2 ≤ n) (hn : n ≤ r * d) {i j : Fin r} (hij : i ≠ j) :
    ∃ e : Fin r → ℕ, ∑ i, e i = n ∧ (∀ i, e i ≤ d) ∧ 1 ≤ e i ∧ 1 ≤ e j := by
  classical
  have hr : 0 < r := by have := i.2; omega
  by_cases h : n < r
  · obtain ⟨S, h1, -, h3⟩ := exists_subsuperset_card_eq (subset_univ {i, j}) (n := n)
      (by rw [card_pair hij]; exact hn2) (by simp; omega)
    refine ⟨fun k => if k ∈ S then 1 else 0, by simp [h3], fun k => ?_, ?_, ?_⟩
    · simp only; split_ifs <;> omega
    · simp [h1 (show i ∈ ({i, j} : Finset (Fin r)) by simp)]
    · simp [h1 (show j ∈ ({i, j} : Finset (Fin r)) by simp)]
  · obtain ⟨e, h1, h2, h3⟩ := sizes hr hn
    have : 1 ≤ n / r := (Nat.one_le_div_iff hr).mpr (by omega)
    exact ⟨e, h1, h2, this.trans (h3 i).1, this.trans (h3 j).1⟩

set_option maxHeartbeats 1000000 in
theorem centre (hd : 1 ≤ d) (hdn : d < n) (hn : n ≤ r * d) (tight : Tight n d D) {i j : Fin r} {v w : ℕ} (hv : v < n) (hw : w < n)
    (h1 : Av n d v (D i)) (h2 : Av n d w (D j)) : v = w := by
  by_contra hvw
  by_cases hij : i = j
  · subst hij
    obtain ⟨A, a1, a2, a3⟩ := exists_subsuperset_card_eq (s := {v}) (t := (range n).erase w) (n := d)
      (by simpa using ⟨hvw, hv⟩) (by simpa using hd) (by rw [card_erase_of_mem (mem_range.mpr hw), card_range]; omega)
    have a4 := a2.trans (erase_subset _ _)
    exact (h1 A a4 a3).mp ((h2 A a4 a3).mpr fun h => (mem_erase.mp (a2 h)).1 rfl) (a1 (mem_singleton_self v))
  obtain ⟨e, e1, e2, e3, e4⟩ := sizes2 hd (by omega) hn hij
  obtain ⟨c, hc⟩ := exists_col e e1
  have hT := (sharp (by omega) hdn tight e1 e2 hc).2
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [hc i]; omega : 0 < (univ.filter fun x => c x = i).card)
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [hc j]; omega : 0 < (univ.filter fun x => c x = j).card)
  have hx := (mem_filter.mp hx).2
  have hy := (mem_filter.mp hy).2
  have hxy : x ≠ y := by rintro rfl; exact hij (hx.symm.trans hy)
  obtain ⟨σ, hσ⟩ := ext_perm (s := {x, y}) (f := fun z => if z = x then ⟨v, hv⟩ else ⟨w, hw⟩) (by
    intro a ha b hb hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Fin.ext_iff, eq_comm])
  have s1 := hσ x (by simp)
  have s2 := hσ y (by simp)
  simp only [ite_true, hxy.symm, ite_false] at s1 s2
  refine absurd (hT σ) (two_fail hij ?_ ?_).ne
  · rintro ⟨A, a1, a2, a3, a4⟩
    exact (h1 A a1 a2).mp a3 (a4 (mem_bl (x := ⟨v, hv⟩).mpr (by rw [← s1]; simpa using hx)))
  · rintro ⟨A, a1, a2, a3, a4⟩
    exact (h2 A a1 a2).mp a3 (a4 (mem_bl (x := ⟨w, hw⟩).mpr (by rw [← s2]; simpa using hy)))

/-- **Equality case for `t = 1`** -/
theorem equal (hd : 2 ≤ d) (hdn : d < n) (hr : 3 ≤ r) (hn : n ≤ r * d) (tight : Tight n d D) : ∃ v < n, ∀ i, Av n d v (D i) := by
  have h : ∀ i, ∃ v < n, Av n d v (D i) := fun i => by
    rcases hn.lt_or_eq with h | h
    · exact stars_lt hd hdn h tight i
    · exact stars_eq' hd hr h tight i
  choose v hv h1 using h
  let i0 : Fin r := ⟨0, by omega⟩
  exact ⟨v i0, hv i0, fun i => by rw [centre (by omega) hdn hn tight (hv i0) (hv i) (h1 i0) (h1 i)]; exact h1 i⟩

end One
