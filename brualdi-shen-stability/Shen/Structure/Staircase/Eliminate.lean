module

public import Shen.Structure.Staircase.GoodRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Staircase
open Finset

variable {m n : ℕ} {A B : Board m n} {δ E : ℝ}

theorem Pattern.small_block (P : Pattern B) (hm : 0 < m) (hn : 0 < n)
    (hd : 0 < δ) (hu : δ ≤ 1) (hE : δ ≤ E)
    (he : (edits A B : ℝ) ≤ E * m * n)
    (sp : ((robustTriples (transpose A) (δ^4)).card : ℝ) ≤ δ^4 * (m : ℝ)^3) :
    ∃ u v, ((P.rows u).card : ℝ) * (P.cols v).card ≤ 12 * E * m * n := by
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun v => (P.cols v).card) univ_nonempty
  let k := (P.cols v).card
  have hk (w) : k ≤ (P.cols w).card := hv w (mem_univ _)
  have hk' : (k : ℝ) ≤ n := by
    exact_mod_cast (show k ≤ n from (card_le_univ _).trans (by simp))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hep : 0 ≤ E * m * n :=
    mul_nonneg (mul_nonneg (hd.le.trans hE) hm'.le) hn'.le
  have hep' : δ * m * n ≤ E * m * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hm'.le) hn'.le
  by_contra! h
  have big (a) : 12 * E * m * n < ((P.rows a).card : ℝ) * k := h a v
  have good (a) : δ * m < ((P.good A k a).card : ℝ) := by
    have aux : ((P.rows a).card : ℝ) * k ≤
        ((P.good A k a).card : ℝ) * k + 6 * edits A B := by
      exact_mod_cast P.good_bound A k a
    have inc := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) (P.good A k a).card)
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [inc, aux, big a, he, hep, hep']
  have hg : 2 * δ^4 * n ≤ k := by
    have hr : ((P.rows none).card : ℝ) ≤ m := by
      exact_mod_cast (show (P.rows none).card ≤ m from (card_le_univ _).trans (by simp))
    have inc := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) k)
    have hp : δ^4 ≤ δ := by
      have h3 : δ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hu 3
      rw [pow_succ]
      exact mul_le_of_le_one_left hd.le h3
    apply le_of_mul_le_mul_left _ hm'
    have hp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hm'.le) hn'.le
    linarith only [inc, big none, hep, hep', hp']
  have bound : ((P.good A k none).card : ℝ) * ((P.good A k (some false)).card *
      ((P.good A k (some true)).card : ℝ)) ≤ δ^4 * (m:ℝ)^3 :=
    le_trans (by exact_mod_cast P.many_triples A hk hg) sp
  have p := mul_pos hd hm'
  have strict {a b c d : ℝ} (ab : a < b) (cd : c < d) (ha : 0 < a) (hc : 0 < c) : a*c < b*d :=
    (mul_lt_mul_of_pos_right ab hc).trans (mul_lt_mul_of_pos_left cd (ha.trans ab))
  have lt := strict (good none)
    (strict (good (some false)) (good (some true)) p p) p (mul_pos p p)
  have h4 : δ^4 ≤ δ^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hd.le _) hu
  have h4' := mul_le_mul_of_nonneg_right h4 (pow_nonneg hm'.le 3)
  linarith only [lt,bound,h4']


/-- Eliminate the exceptional three-by-four pattern using only the
transposed sparsity hypothesis and the one-sided edit budget. -/
theorem eliminate (hm : 0 < m) (hn : 0 < n)
    (hd : 0 < δ) (hu : δ ≤ 1) (hE : δ ≤ E)
    (hs : ∀ i x, IsSign (B i x)) (hb : SignedStaircase B ∨ Exceptional B)
    (he : (edits A B : ℝ) ≤ E * m * n)
    (sp : ((robustTriples (transpose A) (δ^4)).card : ℝ) ≤ δ^4 * (m : ℝ)^3) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ SignedStaircase T ∧
      (edits A T : ℝ) ≤ 13 * E * m * n := by
  rcases hb with hb | hb
  · exact ⟨B,hs,hb,by linarith only [he,Nat.cast_nonneg (α := ℝ) (edits A B)]⟩
  obtain ⟨P⟩ := hb.pattern hs
  obtain ⟨u,v,hc⟩ := P.small_block hm hn hd hu hE he sp
  obtain ⟨T,ht,hsT,hcost⟩ := P.repair u v
  refine ⟨T,ht,hsT,?_⟩
  have bound : (edits A T : ℝ) ≤ (edits A B : ℝ) +
      ((P.rows u).card : ℝ) * (P.cols v).card := by
    exact_mod_cast (edits_triangle A B T).trans (Nat.add_le_add_left hcost _)
  linarith only [he,hc,bound]

/-- Two-sided approximation before restoring balance. -/
theorem two_sided (hm : 0 < m) (hn : 0 < n) (hs : ∀ i x, IsSign (A i x))
    (hd : 0 < δ) (hu : δ ≤ 1)
    (cols : ((robustTriples A (δ^4)).card : ℝ) ≤ δ^4 * (n : ℝ)^3)
    (rows : ((robustTriples (transpose A) (δ^4)).card : ℝ) ≤ δ^4 * (m : ℝ)^3) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ SignedStaircase T ∧
      (edits A T : ℝ) ≤ 130 * δ * m * n := by
  obtain ⟨B,hb,hc,he⟩ := approximate_quartic hs hn hd cols
  obtain ⟨T,ht,hst,he'⟩ := eliminate hm hn hd hu (by linarith : δ ≤ 10 * δ) hb hc he rows
  exact ⟨T,ht,hst,by linarith only [he']⟩

end BrualdiShen.Staircase
