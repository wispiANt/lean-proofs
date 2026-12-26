module

public import CancellativeFive.Sharp

@[expose] public section

/-! Equality in the weighted theorem:
on a cancellative family without shared four-sets every maximiser with
`3125 λ ≥ 1` is uniform on one edge. Pair-covered supports use the strict
argument; otherwise an uncovered pair is merged and the merged point, uniform
on an edge by induction, has unequal derivatives at the pair. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No two distinct edges share four vertices. -/
def U4 (H : Finset (Finset V)) : Prop := ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F

theorem pos_supp {x : V → ℝ} (hx : x ∈ Simplex V) {k : V} (hk : k ∈ supp x) : 0 < x k :=
  lt_of_le_of_ne (hx.1 k) (Ne.symm (mem_filter.mp hk).2)

/-- The uniform conclusion from `∑ x² = 1/5`. -/
theorem uniform_struct {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsMax H x)
    (hpos : 0 < poly H x) (hs : ∑ i, x i ^ 2 = 1 / 5) :
    supp x ∈ H ∧ ∀ i ∈ supp x, x i = 1 / 5 := by
  have x0 := hx.1.1
  have c := cap hc.1 hx hpos
  have t0 : ∀ i ∈ (univ : Finset V), 0 ≤ x i * (1 / 5 - x i) :=
    fun i _ => mul_nonneg (x0 i) (by linarith [c i])
  have tz : ∑ i, x i * (1 / 5 - x i) = 0 := by
    have : ∑ i, x i * (1 / 5 - x i) = 1 / 5 * ∑ i, x i - ∑ i, x i ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, hx.1.2, hs]; ring
  have each := (sum_eq_zero_iff_of_nonneg t0).mp tz
  have val : ∀ i ∈ supp x, x i = 1 / 5 := by
    intro i hi
    have h0 : x i ≠ 0 := (mem_filter.mp hi).2
    rcases mul_eq_zero.mp (each i (mem_univ _)) with h | h
    · exact absurd h h0
    · linarith
  have card5 : (supp x).card = 5 := by
    have := sum_supp x id rfl
    simp only [id] at this
    rw [hx.1.2, sum_congr rfl val, sum_const, nsmul_eq_mul] at this
    have : ((supp x).card : ℝ) = 5 := by linarith
    exact_mod_cast this
  refine ⟨?_, val⟩
  rw [← poly_inSupp_eq H x] at hpos
  unfold poly at hpos
  obtain ⟨E, hE, _⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hE' := mem_filter.mp hE
  have : E = supp x := eq_of_subset_of_card_le hE'.2 (by rw [card5, hc.1 E hE'.1])
  exact this ▸ hE'.1

theorem canc_sub {H H' : Finset (Finset V)} (hc : Canc H) (hs : H' ⊆ H) : Canc H' :=
  ⟨fun E hE => hc.1 E (hs hE), fun A hA B hB C hC => hc.2 A (hs hA) B (hs hB) C (hs hC)⟩

theorem shift_back {x : V → ℝ} {i j : V} (hij : i ≠ j) :
    shift (shift x i j (x j)) i j (-x j) = x := by
  funext k
  unfold shift
  by_cases hk : k = i
  · subst hk; simp
  · by_cases hk' : k = j
    · subst hk'; simp [hk]
    · simp [hk, hk']

/-- **Equality characterization.** -/
theorem eq_char : ∀ (n : ℕ) (H : Finset (Finset V)) (x : V → ℝ), (supp x).card = n → Canc H →
    U4 H → IsMax H x → 1 ≤ 3125 * poly H x → supp x ∈ H ∧ ∀ i ∈ supp x, x i = 1 / 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H x hn hc hu hx hl
  have hpos : 0 < poly H x := by linarith
  by_cases hcov : ∀ i ∈ supp x, ∀ j ∈ supp x, i ≠ j → ∃ E ∈ H, E ⊆ supp x ∧ i ∈ E ∧ j ∈ E
  · have hxc : IsCovMax H x := ⟨hx, hcov⟩
    rcases supp_cases hc hxc hl with h | h | h
    · exact (Bounds.not15 hc hxc hl h).elim
    · exact (Bounds.not16 hc hxc hl h).elim
    · exact uniform_struct hc hx hpos h
  · exfalso
    push Not at hcov
    obtain ⟨i, hi, j, hj, hij, hno⟩ := hcov
    set H' := inSupp H x with hH'
    have hn' : ∀ E ∈ H', ¬ (i ∈ E ∧ j ∈ E) := fun E hE h =>
      hno E (mem_filter.mp hE).1 (mem_filter.mp hE).2 h.1 h.2
    have hx' : IsMax H' x := ⟨hx.1, fun y hy => by
      rw [hH', poly_inSupp_eq]; exact (poly_inSupp_le H x y hy).trans (hx.2 y hy)⟩
    have pxi := pos_supp hx.1 hi
    have pxj := pos_supp hx.1 hj
    set y := shift x i j (x j) with hy
    have hy' := merge hx' hij pxi pxj hn'
    have sy : supp y = (supp x).erase j := supp_shift hij pxi pxj
    have val_eq : poly H' y = poly H' x := le_antisymm (hx'.2 y hy'.1) (hy'.2 x hx.1)
    have hpx : poly H' x = poly H x := poly_inSupp_eq H x
    have hcH' : Canc H' := canc_sub hc (filter_subset _ _)
    have huH' : U4 H' := fun E hE F hF h => hu E (filter_subset _ _ hE) F (filter_subset _ _ hF) h
    have card_y : (supp y).card < n := by
      rw [sy, card_erase_of_mem hj, ← hn]
      have : 0 < (supp x).card := card_pos.mpr ⟨j, hj⟩
      omega
    obtain ⟨hE0, val⟩ := ih _ card_y H' y rfl hcH' huH' hy' (by rw [val_eq, hpx]; exact hl)
    -- constancy along the segment back to `x`
    have back := poly_shift (x := y) hij hn' (-x j)
    rw [shift_back hij, val_eq] at back
    have deq : dpoly H' y i = dpoly H' y j := by nlinarith
    have hiy : i ∈ supp y := by rw [sy]; exact mem_erase.mpr ⟨hij, hi⟩
    have hjy : j ∉ supp y := by rw [sy]; simp
    have y0 := hy'.1.1
    have di : 0 < dpoly H' y i := by
      unfold dpoly
      have hmem : supp y ∈ H'.filter (i ∈ ·) := mem_filter.mpr ⟨hE0, hiy⟩
      have t1 : ∏ k ∈ (supp y).erase i, y k = (1 / 5) ^ 4 := by
        rw [prod_congr rfl fun k hk => val k (mem_of_mem_erase hk), prod_const,
          card_erase_of_mem hiy, hcH'.1 _ hE0]
      calc (0 : ℝ) < ∏ k ∈ (supp y).erase i, y k := by rw [t1]; norm_num
        _ ≤ _ := single_le_sum (f := fun E => ∏ k ∈ E.erase i, y k)
            (fun E _ => prod_nonneg fun k _ => y0 k) hmem
    have dj : dpoly H' y j = 0 := by
      unfold dpoly
      refine sum_eq_zero fun E hE => ?_
      obtain ⟨hEH, hjE⟩ := mem_filter.mp hE
      by_contra hne
      have sub : E.erase j ⊆ supp y := by
        intro k hk
        by_contra hk'
        have : y k = 0 := by simpa [supp] using hk'
        exact hne (prod_eq_zero hk this)
      have c4 : 4 ≤ (E ∩ supp y).card := by
        have : (E.erase j).card = 4 := by rw [card_erase_of_mem hjE, hcH'.1 E hEH]
        rw [← this]
        exact card_le_card (subset_inter (erase_subset _ _) sub)
      have := huH' E hEH _ hE0 c4
      exact hjy (this ▸ hjE)
    linarith

end CancellativeFive.Weighted
