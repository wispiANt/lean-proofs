module

public import StarProof.Sel.Choose
public import StarProof.LastStretch.Pad
public import StarProof.Low.Cross
public import StarProof.Part.Partition

@[expose] public section

open Finset
namespace Sel
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I S R : Finset ι} {D : ι → Finset ℕ → Prop} {d r z k : ℕ}

set_option maxHeartbeats 1000000 in
theorem large_a (hd : 1 ≤ d) (hI : I.card = r) (hM : r * d = z + k + 1)
    (hinc : ∀ i ∈ I, Inc (range (z+k+1)) (ms D i))
    (hSI : S ⊆ I) (hRI : R = I \ S) {x : ι → ℝ} (hx : ∀ i ∈ I, avg (range (z+k)) d (ms D i) ≤ x i)
    (hR : ∀ i ∈ R, x i ≤ 0.4) {ρ U lam θ : ℝ}
    (n : SelNum r S.card R.card ρ U (∑ i ∈ R, x i) (∑ i ∈ R, (1 - ld (range (z+k+1)) d (ms D i))) lam θ)
    (hT : Real.exp (-(lam*U)) ≤ Low.PP S z k (fun _ => d) (fun i A => 1 - ms D i A)) :
    Rainbow d I (range (z+k+1)) D := by
  classical
  set V := range (z+k+1) with hV
  set s := S.card with hs
  set l := R.card with hl
  have hRsub : R ⊆ I := hRI ▸ sdiff_subset
  have hsl : s + l = r := by
    rw [hl, hRI, card_sdiff_of_subset hSI, hI]; have := card_le_card hSI; omega
  have hl194R := n.l194
  have hl194 : 194 ≤ l := by exact_mod_cast hl194R
  have hdl : d ≤ l * d := Nat.le_mul_of_pos_left _ (by omega)
  have hld : s * d + l * d = z+k+1 := by rw [← Nat.add_mul, hsl, hM]
  set c := l * d - 1 with hc
  have hc1 : c + 1 = l * d := by omega
  have hvm : z+k ∈ V := by simp [V]
  have hVt : ∀ i, ld V d (ms D i) = avg (range (z+k)) (d-1) (fun A => ms D i (insert (z+k) A)) := by
    intro i; unfold ld; rw [hV, range_top, range_erase]
  have hl0 : (0:ℝ) < l := by linarith
  have hsubV : range (z+k) ⊆ V := range_subset_range.mpr (by omega)
  have hgood := choose_blocks (S := S) (R := R) (U0 := range (z+k)) (v := z+k) (x := x) hd hc1
    (by rw [card_range]; omega) hs.symm hl.symm (fun i hi => (hinc i (hRsub hi)).mono hsubV)
    (fun i hi => by
      have := (hinc i (hRsub hi)).ins hvm
      rwa [show V.erase (z+k) = range (z+k) from range_erase _] at this)
    (fun i hi => hx i (hRsub hi)) hR n (by unfold AR; exact sum_congr rfl fun i _ => by rw [hVt]) hT
  obtain ⟨Q, q1, q2, C, c1, c2, c3, c4⟩ := pr_exists (fun C => ind_nonneg _)
    (fun i A => by linarith [ms_le (D := D) i A]) _ _ (nodup_toList S) hgood
  obtain ⟨g1, g2, g3⟩ := of_ind c2
  rw [sz_const, length_toList, ← hs, card_range, show z + k - s * d = c by omega] at c3
  have hvC : z+k ∉ C := fun h => by simpa using c1 h
  have hWV : insert (z+k) C ⊆ V := insert_subset hvm (c1.trans hsubV)
  have htop : top (insert (z+k) C) = z+k := top_eq (mem_insert_self _ _) fun x hx => by
    rcases mem_insert.mp hx with h | h
    · exact h.le
    · exact (mem_range.mp (c1 h)).le
  have hWc : (insert (z+k) C).card = l * d := by rw [card_insert_of_notMem hvC, c3, hc1]
  have hld1 : ∀ i, ld (insert (z+k) C) d (ms D i) = avg C (d-1) (fun A => ms D i (insert (z+k) A)) := by
    intro i; unfold ld; rw [htop, erase_insert hvC]
  have hmean : ∀ i, avg (insert (z+k) C) d (ms D i) =
      1/l * avg C (d-1) (fun A => ms D i (insert (z+k) A)) + (1 - 1/l) * avg C d (ms D i) := by
    intro i
    have h1 := avg_split (V := insert (z+k) C) (mem_insert_self _ _) (a := d-1) (by rw [hWc]; omega) (ms D i)
    rw [show d - 1 + 1 = d by omega, erase_insert hvC, hWc, Nat.cast_sub hd] at h1
    have e : (((d:ℝ) - (1:ℕ)) + 1)/((l*d:ℕ):ℝ) = 1/l := by
      have : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      push_cast; field_simp; ring
    rw [e] at h1; exact h1
  have hl1 : 1/(l:ℝ) ≤ 0.006 := by
    rw [div_le_iff₀ hl0]
    exact le_trans (by norm_num : (1:ℝ) ≤ 0.006 * 194) (mul_le_mul_of_nonneg_left hl194R (by norm_num))
  have hl1' : 0 ≤ 1/(l:ℝ) := by positivity
  have hsum : ∑ i ∈ R, avg (insert (z+k) C) d (ms D i) = XR D R d l C + 1 - AR D R d (z+k) C / l := by
    simp only [hmean]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold XR AR
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← hl]
    field_simp; ring
  have hB : ∑ i ∈ R, (1 - ld (insert (z+k) C) d (ms D i)) = AR D R d (z+k) C := by
    unfold AR; exact sum_congr rfl fun i _ => by rw [hld1]
  have hRb : Rainbow d R (insert (z+k) C) D := by
    refine Parts.partition hd R _ (by omega) (by rw [hWc]) (fun i hi => (hinc i (hRsub hi)).mono hWV) (fun i hi => ?_) ?_ ?_
    · rw [hmean]
      have h1 : avg C (d-1) (fun A => ms D i (insert (z+k) A)) ≤ 1 :=
        avg_le (by rw [c3]; omega) fun _ _ _ => ms_le _ _
      have h2 := g3 i hi
      have h3 : 0 ≤ avg C d (ms D i) := mean_nonneg i
      have := mul_le_mul_of_nonneg_left h1 hl1'
      have := mul_nonneg hl1' h3
      norm_num at *; linarith
    · rw [hsum, ← hl, div_le_iff₀ hl0]
      refine g2.trans ?_
      have h4 : (0.24:ℝ) ≤ 0.24 / ((l:ℝ) - 1) * l := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      rw [add_mul]; linarith
    · rw [hsum, hB]; exact g1
  refine Rainbow.union (S := S) (R := R) (U := range (z+k)) (Q := Q) hsubV hWV
    (fun i hi => ?_) (fun i hi j hj => q2 i (mem_toList.mpr hi) j (mem_toList.mpr hj)) (fun i hi => ?_) hRb
    fun i hi => ?_
  · obtain ⟨a1, a2, a3⟩ := q1 i (mem_toList.mpr hi)
    refine ⟨a1, a2, ?_⟩
    by_contra hn
    exact a3 (by rw [ms_not hn]; ring)
  · rw [disjoint_insert_right]
    exact ⟨fun h => by simpa using (q1 i (mem_toList.mpr hi)).1 h, c4 i (mem_toList.mpr hi)⟩
  · by_cases h : i ∈ S
    · exact Or.inl h
    · exact Or.inr (by rw [hRI]; exact mem_sdiff.mpr ⟨hi, h⟩)

end Sel
