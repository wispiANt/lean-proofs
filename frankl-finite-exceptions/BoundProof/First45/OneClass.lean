module

public import BoundProof.First45.Ranks

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem geom_shift {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/4) (N : ℕ) : ∑ j ∈ Icc 1 N, q^j ≤ 2*q := by
  have h2 : ∑ j ∈ Icc 1 N, q^j = q * ∑ i ∈ range N, q^i := by
    have : Icc 1 N = Ico 1 (N+1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_one]
  rw [h2]
  have := geom_part h0 h1 N
  nlinarith

/-- a set of numbers with small differences is small -/
theorem few_close {C : Finset ℕ} {l : ℕ} (h : ∀ x ∈ C, ∀ y ∈ C, y ≤ x + l) : C.card ≤ l + 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have : C ⊆ Icc (C.min' hC) (C.min' hC + l) := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx, h _ (min'_mem _ _) x hx⟩
  have := card_le_card this
  rw [Nat.card_Icc] at this; omega

namespace Par
variable {w T : ℝ} {r t n N d : ℕ} (H : Par w T r t n N d) {D : Finset (Finset ℕ)}
include H

theorem one_class (F : Fam r t n d D) (hD : ∀ j, r*j ≤ N → j ≤ d → (rk n d (N-r*j) j).card ≤ D.card) :
    ∃ K ≤ d, (r:ℝ)*K ≤ t*Real.exp (-(T/2)) ∧
      (1 - 14*w) * (rk n d (N-r*K) K).card ≤ ((D ∩ rk n d (N-r*K) K).card : ℝ) := by
  classical
  have w0 := H.w0; have w1 := H.w1; have hr := H.hr; have hN := H.hN
  have hcl : ∀ X ∈ D, ∃ j, r*j ≤ N ∧ (X \ range (N - r*j)).card = j :=
    fun X hX => class_exists F hN (by omega) hX
  choose! c hc1 hc2 using hcl
  have hcd : ∀ X ∈ D, c X ≤ d := fun X hX => by
    rw [← F.card X hX]; exact (hc2 X hX).ge.trans (card_le_card sdiff_subset)
  have hrk : ∀ X ∈ D, X ∈ rk n d (N - r*c X) (c X) := fun X hX => mem_rk.mpr ⟨F.sub X hX, F.card X hX, hc2 X hX⟩
  set S : ℝ := (D.card : ℝ) with hS
  have hDS : ∀ j, r*j ≤ N → j ≤ d → ((rk n d (N-r*j) j).card : ℝ) ≤ S := fun j h1 h2 => by rw [hS]; exact_mod_cast hD j h1 h2
  have hS0 : 0 < S := by
    have h1 := hDS 0 (by simp) (Nat.zero_le _)
    rw [H.rank_card (by simp) (Nat.zero_le _)] at h1
    refine lt_of_lt_of_le ?_ h1
    have := Nat.choose_pos (show d ≤ N by have := H.d2; omega)
    simpa using this
  set L : ℝ := t*Real.exp (-(T/2)) with hL
  have hL0 : 0 ≤ L := by positivity
  let g : ℕ → Finset ℕ → Prop := fun m X => Good r n N (N - r*c X) (m/7) X
  let D1 := D.filter fun X => L < r*c X
  let D2 := D.filter fun X => (r:ℝ)*c X ≤ L ∧ ¬ g 1 X
  let D3 := D.filter fun X => (r:ℝ)*c X ≤ L ∧ g 1 X
  have hsplit : D ⊆ D1 ∪ (D2 ∪ D3) := by
    intro X hX
    rcases lt_or_ge L (r*c X) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hX, h⟩)
    · by_cases h1 : g 1 X
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hX, h, h1⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hX, h, h1⟩))
  -- many labels in the block
  have h1 : (D1.card : ℝ) ≤ 2*w*S := by
    have hcov : D1 ⊆ ((Icc 1 d).filter fun j => r*j ≤ N ∧ L < r*j).biUnion fun j => rk n d (N-r*j) j := by
      intro X hX
      obtain ⟨hX, h⟩ := mem_filter.mp hX
      refine mem_biUnion.mpr ⟨c X, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hcd X hX⟩, hc1 X hX, h⟩, hrk X hX⟩
      by_contra hn
      have : c X = 0 := by omega
      rw [this] at h; simp at h; linarith
    have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    refine h2.trans ((sum_le_sum (g := fun j => w^j * S) fun j hj => ?_).trans ?_)
    · obtain ⟨hj, hj1, hj2⟩ := mem_filter.mp hj
      refine (H.rank_small hj1 (mem_Icc.mp hj).2 hj2).trans ?_
      gcongr
      exact hDS 0 (by simp) (Nat.zero_le _)
    · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      rw [← sum_mul]
      gcongr
      exact geom_shift w0.le (by linarith) d
  -- large error
  have h2 : (D2.card : ℝ) ≤ 12*w*S := by
    let E : ℕ → Finset (Finset ℕ) := fun l => D.filter fun X => (r:ℝ)*c X ≤ L ∧ ¬ g l X ∧ g (l+1) X
    have hcov : D2 ⊆ (Icc 1 (14*n)).biUnion E := by
      intro X hX
      obtain ⟨hX, h, hb⟩ := mem_filter.mp hX
      have hex : ∃ m, g m X := ⟨14*n, by
        have := good_top (n := n) (N := N) (r := r) (N - r*c X) X (by omega) (by omega) (by omega)
        change Good _ _ _ _ _ _
        rwa [show ((14*n:ℕ):ℝ)/7 = 2*n by push_cast; ring]⟩
      have hm := Nat.find_spec hex
      have hm0 : Nat.find hex ≤ 14*n := Nat.find_min' hex (by
        have := good_top (n := n) (N := N) (r := r) (N - r*c X) X (by omega) (by omega) (by omega)
        change Good _ _ _ _ _ _
        rwa [show ((14*n:ℕ):ℝ)/7 = 2*n by push_cast; ring])
      have hm1 : 1 < Nat.find hex := by
        by_contra hn
        refine hb (Good.mono hm ?_)
        have : ((Nat.find hex : ℕ):ℝ) ≤ (1:ℕ) := by exact_mod_cast (by omega : Nat.find hex ≤ 1)
        gcongr
      obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hl] at hm hm0 hm1
      exact mem_biUnion.mpr ⟨l, mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_filter.mpr ⟨hX, h, Nat.find_min hex (by omega), hm⟩⟩
    have hE : ∀ l ∈ Icc 1 (14*n), ((E l).card : ℝ) ≤ 3*(2*w)^l*S := by
      intro l hl
      let C := (E l).image c
      have hC : C.card ≤ l + 1 := by
        refine few_close fun x hx y hy => ?_
        obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
        obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
        obtain ⟨hX, -, -, gX⟩ := mem_filter.mp hX
        obtain ⟨hY, -, -, gY⟩ := mem_filter.mp hY
        have h3 := two_rows F hN hr hY hX (hc1 Y hY) (hc1 X hX) gY gX
        have h4 := (le_abs_self _).trans h3
        have h5 : (c Y : ℝ) < (c X + l + 1 : ℕ) := by push_cast at h4 ⊢; have : (0:ℝ) ≤ l := Nat.cast_nonneg _; linarith
        have : c Y < c X + l + 1 := by exact_mod_cast h5
        omega
      have hcov : E l ⊆ C.biUnion fun j => (rk n d (N-r*j) j).filter fun X => ¬ Good r n N (N-r*j) (l/7) X := by
        intro X hX
        obtain ⟨hX', -, hb, -⟩ := mem_filter.mp hX
        exact mem_biUnion.mpr ⟨c X, mem_image_of_mem _ hX, mem_filter.mpr ⟨hrk X hX', hb⟩⟩
      have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
      rw [Nat.cast_sum] at h2
      refine h2.trans ((sum_le_sum (g := fun _ => 3*w^l*S) fun j hj => ?_).trans ?_)
      · obtain ⟨X, hX, rfl⟩ := mem_image.mp hj
        obtain ⟨hX', hs, -, -⟩ := mem_filter.mp hX
        refine (H.rare (l := l) (hcd X hX') hs).trans ?_
        gcongr
        exact hDS _ (hc1 X hX') (hcd X hX')
      · rw [sum_const, nsmul_eq_mul]
        have h3 : (C.card : ℝ) ≤ 2^l := by
          have := Nat.lt_two_pow_self (n := l)
          exact_mod_cast (by omega : C.card ≤ 2^l)
        calc _ ≤ 2^l * (3*w^l*S) := by gcongr
          _ = _ := by rw [mul_pow]; ring
    have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    refine h2.trans ((sum_le_sum hE).trans ?_)
    rw [← sum_mul, ← mul_sum]
    have := geom_shift (q := 2*w) (by linarith) (by linarith) (14*n)
    exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
  have h3 : S ≤ D1.card + (D2.card + D3.card) := by
    have := (card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    rw [hS]; exact_mod_cast this
  have h4 : (1 - 14*w)*S ≤ D3.card := by linarith
  have h5 : 0 < D3.card := by
    have : (0:ℝ) < D3.card := lt_of_lt_of_le (mul_pos (by linarith) hS0) h4
    exact_mod_cast this
  obtain ⟨X₀, hX₀⟩ := card_pos.mp h5
  obtain ⟨m1, m2, m3⟩ := mem_filter.mp hX₀
  refine ⟨c X₀, hcd _ m1, m2, ?_⟩
  have h6 : D3 ⊆ D ∩ rk n d (N-r*c X₀) (c X₀) := by
    intro X hX
    obtain ⟨n1, n2, n3⟩ := mem_filter.mp hX
    have h7 := two_rows F hN hr n1 m1 (hc1 X n1) (hc1 _ m1) n3 m3
    have h8 := abs_lt.mp (h7.trans_lt (by norm_num : (6:ℝ)*((1:ℕ)/7) < 1))
    have h9 : c X = c X₀ := by
      have a1 : (c X : ℝ) < (c X₀ + 1 : ℕ) := by push_cast; linarith
      have a2 : (c X₀ : ℝ) < (c X + 1 : ℕ) := by push_cast; linarith
      have a1 := Nat.cast_lt.mp a1; have a2 := Nat.cast_lt.mp a2; omega
    exact mem_inter.mpr ⟨n1, h9 ▸ hrk X n1⟩
  have h7 : (D3.card : ℝ) ≤ (D ∩ rk n d (N-r*c X₀) (c X₀)).card := by exact_mod_cast card_le_card h6
  refine le_trans ?_ (h4.trans h7)
  have := hDS _ (hc1 _ m1) (hcd _ m1)
  gcongr; linarith

end Par
end First45
