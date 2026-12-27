module

public import PachTardos.Counting

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {n : ℕ} {B : ℝ} {x y : α}

omit [DecidableEq α] in
lemma prefix_pos (hw : ∀ i ∈ I, 1 ≤ w i) (n : ℕ) : 0 < F w I (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F_succ (n+1)]
    exact add_pos_of_pos_of_nonneg ih (sum_nonneg fun E he =>
      (wt_pos hw (mem_powersetCard.mp he).1).le)

lemma geometric (hw : ∀ i ∈ I, 0 ≤ w i) {c : ℝ} (hn : 1 ≤ n)
    (hg : 0 ≤ growth w I c n) : (c-1)*delta w I n < F w I n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h,delta]
    have h1 := growth_prev hw c n hg
    have h2 := ih (by omega) h1
    have hd : delta w I (n+1) = delta w I n + F w I n := sum_range_succ _ _
    rw [hd]
    unfold growth at h1
    linarith only [h2,h1]

lemma delta_remove (hx : x ∈ I) (n : ℕ) : delta w I (n+1) =
    F w (I.erase x) n + (1 + w x) * delta w (I.erase x) n := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    have hh := F_insert (w := w) (notMem_erase x I) n
    rw [insert_erase hx] at hh
    unfold delta at *
    rw [sum_range_succ,ih,hh,sum_range_succ _ n]
    ring

lemma marked (hw : ∀ i ∈ I, 1 ≤ w i) (hb : 2 ≤ B) (hn : 1 ≤ n)
    (hg : 0 ≤ growth w I (B^2) (n+1)) (hx : x ∈ I) (he : w x = B) :
    delta w I (n+1) < penalty w I n x := by
  have hp : ∀ i ∈ I, 0 ≤ w i := fun i hi => zero_le_one.trans (hw i hi)
  have h1 := geometric (I := I.erase x) (fun _ h => hp _ (mem_of_mem_erase h))
    hn (growth_remove hp hx hg)
  have h2 : 0 ≤ delta w (I.erase x) n := by
    refine sum_nonneg fun j _ => ?_
    cases j with
    | zero => simp
    | succ j => exact (prefix_pos (fun _ h => hw _ (mem_of_mem_erase h)) j).le
  rw [delta_remove hx, penalty,he]
  have h3 : 1+B ≤ B^2-1 := by nlinarith
  have h4 := (mul_le_mul_of_nonneg_right h3 h2).trans_lt h1
  have h5 : 2 ≤ (B-1)*B := by nlinarith
  nlinarith only [h4, mul_le_mul_of_nonneg_right h5
    (le_trans (mul_nonneg (by linarith : 0 ≤ 1+B) h2) h4.le)]

theorem active_contradiction (hw : ∀ i ∈ I, 1 ≤ w i) (hb : 2 ≤ B) (hn : 1 ≤ n)
    (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) (hex : w x = B) (hey : w y = B)
    (hz : (∑ i ∈ I, w i) ≤ (2*B+1)*↑(n+1 : ℕ)-2)
    (hl : (B^2-1)*F w I (n+1) ≤ total w I (n+1)) : False := by
  have hg : 0 ≤ growth w I (B^2) (n+1) := by
    rw [growth,F_succ (n+1)]
    linarith
  have hm : 2*delta w I (n+1) < ∑ i ∈ I, penalty w I n i := by
    have hs : ({x,y} : Finset α) ⊆ I := insert_subset hx (singleton_subset_iff.mpr hy)
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg (f := penalty w I n) hs ?_)
    · rw [sum_insert (by simp [hne]),sum_singleton,two_mul]
      exact add_lt_add (marked hw hb hn hg hx hex) (marked hw hb hn hg hy hey)
    · intro i hi _
      have h1 := hw i hi
      refine mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (zero_le_one.trans h1)) ?_
      cases n with
      | zero => simp
      | succ n => exact (prefix_pos (fun _ h => hw _ (mem_of_mem_erase h)) n).le
  have he := extension_identity w I n
  have hf := prefix_pos hw n
  have h1 : 2*B-1 ≤ B^2-1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hz hf.le
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n+1)) hf.le)
  have h4 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n+1))
  push_cast at he h2 h3 h4
  linarith only [he,hm,h2,h3,h4]
end PT.Rank
