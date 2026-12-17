module

public import Kurz.Basic
import Kurz.Intersection
import Kurz.Extraction
import Kurz.One
import Kurz.Partition

noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {S : Finset V} {r d : ℕ} {e : ℝ}

private def rest (S : Finset V) (C : Finset (Space V)) :=
  S.filter fun x => ∀ K ∈ C, x ∉ K

private structure Good (S : Finset V) (r d : ℕ) (e : ℝ) (K : Space V) : Prop where
  dvd : scale r ∣ (pts K).card
  upper : ((pts K).card : ℝ) ≤ 2 * d * (scale r : ℝ)
  holes : (((pts K) \ S).card : ℝ) ≤ 2 * e * (pts K).card
  sparse : ∀ x ∉ K, (∑ u ∈ pts K, ind S (x + u)) ≤ e * (pts K).card

private def loss (r d : ℕ) (e : ℝ) : ℝ := 10 * e * (d : ℝ)^2 * scale r

private theorem step_loss (hd : 0 < d) (he : 0 < e)
    {C : Finset (Space V)} {K : Space V} (hc : C.card ≤ d)
    (hg : ∀ L ∈ C, Good S r d e L) (hk : Good S r d e K)
    (hit : (rest S C ∩ pts K).Nonempty) :
    ((pts K).card : ℝ) + (rest S (insert K C)).card ≤ (rest S C).card + loss r d e := by
  have hr : rest S (insert K C) = rest S C \ pts K := by
    ext x
    simp [rest, pts, and_left_comm, and_comm]
  have hi := card_sdiff_add_card_inter (rest S C) (pts K)
  have hj := card_sdiff_add_card_inter (pts K) (rest S C)
  rw [inter_comm] at hj
  have hh : (pts K \ rest S C) ⊆ (pts K \ S) ∪ C.biUnion (fun L => pts K ∩ pts L) := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    by_cases hs : x ∈ S
    · simp only [rest, mem_filter, hs, true_and] at hx2
      push Not at hx2
      obtain ⟨L,hl,hxL⟩ := hx2
      exact mem_union_right _ (mem_biUnion.mpr ⟨L,hl,mem_inter.mpr
        ⟨hx1,mem_filter.mpr ⟨mem_univ _,hxL⟩⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx1,hs⟩)
  have ht := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hl : ((pts K \ rest S C).card : ℝ) ≤ loss r d e := by
    have hp : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hc' : (C.card : ℝ) ≤ d := by exact_mod_cast hc
    have ha := mul_le_mul_of_nonneg_left hk.upper he.le
    calc
      _ ≤ (((pts K \ S).card : ℝ) + ∑ L ∈ C, ((pts K ∩ pts L).card : ℝ)) := by
        exact_mod_cast ht
      _ ≤ 4 * e * d * scale r + ∑ _L ∈ C, 6 * e * d * scale r := by
        apply add_le_add
        · linarith [hk.holes]
        apply sum_le_sum
        intro L hL
        obtain ⟨x,hx⟩ := hit
        obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
        have hw : ∃ x ∈ K, x ∉ L := ⟨x,(mem_filter.mp hx2).2,(mem_filter.mp hx1).2 L hL⟩
        linarith [overlap hw hk.holes (hg L hL).sparse,
          mul_le_mul_of_nonneg_left (hg L hL).upper he.le]
      _ ≤ loss r d e := by
        rw [sum_const,nsmul_eq_mul]
        unfold loss
        linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ 6 * e * d * scale r by positivity),
          mul_le_mul_of_nonneg_right hp (show 0 ≤ 4 * e * d * scale r by positivity)]
  rw [hr]
  have hi' := congrArg (Nat.cast : ℕ → ℝ) hi
  have hj' := congrArg (Nat.cast : ℕ → ℝ) hj
  push_cast at hi' hj'
  linarith

private theorem small_loss (hd : 0 < d) (he : 0 < e) (ht : 1000 * e * (d : ℝ)^3 < 1)
    {n : ℕ} (hn : n ≤ d + 1) (r : ℕ) :
    (n : ℝ) * loss r d e < (scale r : ℝ) / 8 := by
  have hm : (0 : ℝ) < scale r := by exact_mod_cast scale_pos' r
  have hnd : (n : ℝ) ≤ 2 * d := by exact_mod_cast (show n ≤ 2*d by omega)
  unfold loss
  linarith [mul_le_mul_of_nonneg_right hnd (show 0 ≤ 10 * e * (d : ℝ)^2 * scale r by positivity),
    mul_lt_mul_of_pos_right ht hm]

/-- Charge a space only for its holes and points already covered.
If the remainder never gets small, d+1 steps contradict the total size. -/
public theorem finish (h : Input S r d) : Finish S r d := by
  intro b e he hb ht hm hd hr ho hex
  have hm' : 8 * (d : ℝ) ≤ scale r := by exact_mod_cast hm
  have hp : 0 < (scale r : ℝ) := by exact_mod_cast scale_pos' r
  by_contra hns
  have run (n : ℕ) (hn : n ≤ d + 1) :
      ∃ C : Finset (Space V), C.card = n ∧ (∀ K ∈ C, Good S r d e K) ∧
        (∑ K ∈ C, ((pts K).card : ℝ)) + (rest S C).card ≤
          (S.card : ℝ) + n * loss r d e := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp, by simp [rest]⟩
    | succ n ih =>
      obtain ⟨C,hc,hg,hcap⟩ := ih (by omega)
      have hlarge : (scale r : ℝ) / 8 ≤ (rest S C).card := by
        by_contra! hs
        exfalso
        apply hns
        have hk : ∀ K ∈ C, scale r ∣ (pts K).card := fun K hK => (hg K hK).dvd
        apply partition_of_exact h C hk (hex C hk _)
        apply lt_of_le_of_lt (norm_bound S d C)
        unfold rest at hs hcap
        linarith [small_loss h.pos he ht (show n ≤ d + 1 by omega) r]
      obtain ⟨K,hit,hdv,hu,hh,hout⟩ := extractSpace h he hb ht hm hd hr ho
        (rest S C) (filter_subset _ _) hlarge
      have hk : Good S r d e K := ⟨hdv,hu,hh,hout⟩
      have hnK : K ∉ C := by
        intro hmem
        obtain ⟨x,hx⟩ := hit
        obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
        exact (mem_filter.mp hx1).2 K hmem (mem_filter.mp hx2).2
      refine ⟨insert K C, by rw [card_insert_of_notMem hnK, hc], ?_, ?_⟩
      · intro L hL
        rcases mem_insert.mp hL with rfl|hl
        · exact hk
        exact hg _ hl
      rw [sum_insert hnK, Nat.cast_succ]
      linarith [step_loss h.pos he (show C.card ≤ d by omega) hg hk hit]
  obtain ⟨C,hc,hg,hcap⟩ := run (d+1) le_rfl
  have hmin : (∑ _K ∈ C, (scale r : ℝ)) ≤ ∑ K ∈ C, ((pts K).card : ℝ) := by
    apply sum_le_sum
    intro K hk
    have hpK : 0 < (pts K).card :=
      card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩⟩
    exact_mod_cast Nat.le_of_dvd hpK (hg K hk).dvd
  rw [sum_const, nsmul_eq_mul, hc] at hmin
  have hsmall := small_loss h.pos he ht (show d+1 ≤ d+1 from le_rfl) r
  push_cast at hmin hsmall hcap
  linarith [card_real h, Nat.cast_nonneg (α := ℝ) (rest S C).card, Nat.cast_nonneg (α := ℝ) d]
end Kurz
