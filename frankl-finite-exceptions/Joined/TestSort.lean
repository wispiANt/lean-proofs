module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Finite.Lemmas
public import Joined.Window.Defs

@[expose] public section

/-! Rearranging a linear threshold against a shifted slice test (§6.2). -/

open Finset Window

noncomputable section

namespace Diffuse

def sliceThresholdLoss {n : ℕ} (d : ℕ) (f : Test n) (c : Fin n → ℝ) : ℝ :=
  ∑ X ∈ slice n d, |f X - (if 0 ≤ score c X then 1 else 0)|

private def rowSwap {n : ℕ} (i j : Fin n) (X : Row n) : Row n :=
  X.map (Equiv.swap i j).toEmbedding

private theorem mem_rowSwap {n : ℕ} {i j z : Fin n} {X : Row n} :
    z ∈ rowSwap i j X ↔ Equiv.swap i j z ∈ X := by
  simp [rowSwap, Finset.mem_map_equiv]

private theorem rowSwap_twice {n : ℕ} (i j : Fin n) (X : Row n) :
    rowSwap i j (rowSwap i j X) = X := by
  ext z
  simp only [mem_rowSwap, Equiv.swap_apply_self]

private theorem rowSwap_slice {n d : ℕ} (i j : Fin n) {X : Row n} (hX : X ∈ slice n d) :
    rowSwap i j X ∈ slice n d := by
  simpa [rowSwap, slice] using hX

private theorem rowSwap_eq_shift {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {X : Row n} (hi : i ∈ X) (hj : j ∉ X) :
    rowSwap i j X = rightShift X i j := by
  ext z
  rw [mem_rowSwap]
  by_cases hzi : z = i
  · subst z
    simp [rightShift, hij, hj]
  by_cases hzj : z = j
  · subst z
    simp [rightShift, hi]
  simp [rightShift, hzi, hzj, Equiv.swap_apply_of_ne_of_ne hzi hzj]

private theorem rowSwap_fixed {n : ℕ} {i j : Fin n} {X : Row n}
    (h : i ∈ X ↔ j ∈ X) : rowSwap i j X = X := by
  ext z
  rw [mem_rowSwap]
  by_cases hzi : z = i
  · subst z
    simpa using h.symm
  by_cases hzj : z = j
  · subst z
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]

private def threshold (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

private theorem threshold_pair_loss {a b s t : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hab : a ≤ b) (hts : t ≤ s) :
    |a - threshold t| + |b - threshold s| ≤ |a - threshold s| + |b - threshold t| := by
  by_cases ht : 0 ≤ t
  · simp [threshold, ht, ht.trans hts]
  by_cases hs : 0 ≤ s
  · simp only [threshold, ht, hs, ite_true, ite_false, sub_zero]
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1,
      abs_of_nonpos (sub_nonpos.mpr ha.2), abs_of_nonpos (sub_nonpos.mpr hb.2)]
    linarith
  simp [threshold, ht, hs]

private theorem swap_pair_loss {n d : ℕ} {f : Test n} (hf : ShiftedTest (d := d) f)
    {c : Fin n → ℝ} {i j : Fin n} (hij : i < j) (hc : c j ≤ c i)
    {X : Row n} (hX : X ∈ slice n d) :
    |f X - threshold (score c (rowSwap i j X))| + |f (rowSwap i j X) - threshold (score c X)| ≤
      |f X - threshold (score c X)| + |f (rowSwap i j X) - threshold (score c (rowSwap i j X))| := by
  have hstep (Y : Row n) (hY : Y ∈ slice n d) (hi : i ∈ Y) (hj : j ∉ Y) :=
    threshold_pair_loss (s := score c Y) (t := score c (rowSwap i j Y))
      (hf.1 Y hY) (hf.1 _ (rowSwap_slice i j hY))
      (by rw [rowSwap_eq_shift hij.ne hi hj]; exact hf.2 Y hY i hi j hj hij)
      (by
        rw [rowSwap_eq_shift hij.ne hi hj, score, score, rightShift,
          Finset.sum_insert (fun hj' => hj (Finset.mem_of_mem_erase hj')),
          ← Finset.sum_erase_add _ c hi]
        linarith)
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · rw [rowSwap_fixed (by simp [hi, hj])]
  · exact hstep X hX hi hj
  · have hyi : i ∈ rowSwap i j X := by simpa [mem_rowSwap] using hj
    have hyj : j ∉ rowSwap i j X := by simpa [mem_rowSwap] using hi
    have hh := hstep (rowSwap i j X) (rowSwap_slice i j hX) hyi hyj
    rw [rowSwap_twice] at hh
    simpa only [add_comm] using hh
  · rw [rowSwap_fixed (by simp [hi, hj])]

/-- An inversion transposition weakly improves the threshold approximation. -/
theorem sliceThresholdLoss_swap {n d : ℕ} {f : Test n} (hf : ShiftedTest (d := d) f)
    {c : Fin n → ℝ} {i j : Fin n} (hij : i < j) (hc : c j ≤ c i) :
    sliceThresholdLoss d f (c ∘ Equiv.swap i j) ≤ sliceThresholdLoss d f c := by
  have hs (X : Row n) : score (c ∘ Equiv.swap i j) X = score c (rowSwap i j X) := by
    rw [score, score, rowSwap, Finset.sum_map]
    rfl
  have invSum (g : Row n → ℝ) :
      (∑ X ∈ slice n d, g (rowSwap i j X)) = ∑ X ∈ slice n d, g X :=
    Finset.sum_nbij' (rowSwap i j) (rowSwap i j) (fun _ => rowSwap_slice i j)
      (fun _ => rowSwap_slice i j) (fun X _ => rowSwap_twice i j X)
      (fun X _ => rowSwap_twice i j X) (fun _ _ => rfl)
  let l (X : Row n) := |f X - threshold (score (c ∘ Equiv.swap i j) X)|
  let k (X : Row n) := |f X - threshold (score c X)|
  have hsum : (∑ X ∈ slice n d, (l X + l (rowSwap i j X))) ≤
      ∑ X ∈ slice n d, (k X + k (rowSwap i j X)) := by
    apply Finset.sum_le_sum
    intro X hX
    simpa only [l, k, hs, rowSwap_twice] using swap_pair_loss hf hij hc hX
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, invSum, invSum] at hsum
  change (∑ X ∈ slice n d, l X) ≤ (∑ X ∈ slice n d, k X)
  linarith only [hsum]

private theorem potential_swap {n : ℕ} (c : Fin n → ℝ) {i j : Fin n}
    (hij : i < j) (hc : c j < c i) :
    (∑ k, (k.val : ℝ) * c k) < ∑ k, (k.val : ℝ) * c (Equiv.swap i j k) := by
  let U : Finset (Fin n) := univ
  let S := (U.erase i).erase j
  have hi : i ∈ U := mem_univ _
  have hj : j ∈ U.erase i := mem_erase.mpr ⟨hij.ne', mem_univ _⟩
  have split_sum (g : Fin n → ℝ) : (∑ k, g k) = (∑ k ∈ S, g k) + g j + g i := by
    rw [Finset.sum_erase_add _ g hj, Finset.sum_erase_add _ g hi]
  rw [split_sum, split_sum (fun k => (k.val : ℝ) * c (Equiv.swap i j k))]
  have hS : (∑ k ∈ S, (k.val : ℝ) * c (Equiv.swap i j k)) = ∑ k ∈ S, (k.val : ℝ) * c k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [hS, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
  nlinarith [mul_pos (sub_pos.mpr hval) (sub_pos.mpr hc)]

/-- The coefficients can be put in increasing order without increasing
absolute test error. A permutation keeps the complete coefficient multiset. -/
theorem sliceThresholdLoss_sort {n d : ℕ} (f : Test n) (hf : ShiftedTest (d := d) f)
    (c : Fin n → ℝ) :
    ∃ e : Equiv.Perm (Fin n), Monotone (c ∘ e) ∧
      sliceThresholdLoss d f (c ∘ e) ≤ sliceThresholdLoss d f c := by
  classical
  let loss (e : Equiv.Perm (Fin n)) := sliceThresholdLoss d f (c ∘ e)
  let pot (e : Equiv.Perm (Fin n)) := ∑ k, (k.val : ℝ) * c (e k)
  let U : Set (Equiv.Perm (Fin n)) := Set.univ
  obtain ⟨m, -, hm⟩ := Set.exists_min_image U loss (Set.toFinite U)
    ⟨Equiv.refl _, Set.mem_univ _⟩
  let mins : Set (Equiv.Perm (Fin n)) := {e | loss e = loss m}
  have hmins : mins.Nonempty := ⟨m, rfl⟩
  obtain ⟨e, he, hpot⟩ := Set.exists_max_image mins pot (Set.toFinite mins) hmins
  have hle : loss e = loss m := he
  have hbase : loss e ≤ loss (Equiv.refl _) :=
    hle.le.trans (hm (Equiv.refl _) (Set.mem_univ _))
  refine ⟨e, ?_, hbase⟩
  intro i j hij
  change c (e i) ≤ c (e j)
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  by_contra hc
  have hci : c (e j) < c (e i) := lt_of_not_ge hc
  let swap := Equiv.swap i j
  let e' := swap.trans e
  have hd : loss e' ≤ loss e := by
    change sliceThresholdLoss d f ((c ∘ e) ∘ swap) ≤ sliceThresholdLoss d f (c ∘ e)
    exact sliceThresholdLoss_swap hf hij hci.le
  have hm' : e' ∈ mins :=
    le_antisymm (hd.trans hle.le) (hm e' (Set.mem_univ _))
  have hlt : pot e < pot e' := potential_swap (c ∘ e) hij hci
  exact (not_lt_of_ge (hpot e' hm')) hlt

end Diffuse
