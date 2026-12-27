module

public import PachTardos.One

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

variable {q : Prob n}

structure Closed (p : Prob n) : Prop where
  order : Antitone p
  range : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2

@[simp] lemma mem_support : a ∈ support p ↔ 0 < p a := by classical simp [support]

lemma Closed.zero (h : Closed p) (ha : a ∉ support p) : p a = 0 :=
  le_antisymm (not_lt.mp (mt mem_support.mpr ha)) (h.range a).1

lemma Closed.initial (h : Closed p) : support p = first n (support p).card := by
  apply before_first
  intro i hi j hj
  by_contra! e
  exact (mem_sdiff.mp hj).2 (mem_support.mpr ((mem_support.mp hi).trans_le (h.order e)))

lemma Closed.restrict (h : Closed p) (A : Family n) :
    mass p A = mass p (A ∩ (support p).powerset) := by
  symm
  refine sum_subset inter_subset_left fun X hx hn => ?_
  obtain ⟨i,hi,he⟩ := not_subset.mp (show ¬ X ⊆ support p from fun e =>
    hn (mem_inter.mpr ⟨hx,mem_powerset.mpr e⟩))
  exact prod_eq_zero (mem_univ i) (by simp [hi,h.zero he])

lemma Closed.small (h : Closed p) (ht : (support p).card < t)
    (hc : cross t A A) : mass p A = 0 := by
  rw [h.restrict]
  have he : A ∩ (support p).powerset = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun X hx => ?_
    obtain ⟨hx,hs⟩ := mem_inter.mp hx
    have hh := hc X hx X hx
    rw [inter_eq_left.mpr Subset.rfl] at hh
    exact ht.not_ge (hh.trans (card_le_card (mem_powerset.mp hs)))
  simp [he,mass]

structure Extension (p q : Prob n) : Prop where
  base : Closed p
  cap : capped q
  same : ∀ j ∈ support p, p j = q j
  less : ∀ j ∈ support p, ∀ i ∉ support p, q i < q j
  tiny : ∀ i ∉ support p, n < odds q i ∧ q i < 1/2

lemma Closed.extend (h : Closed p) (hs : (support p).Nonempty) : ∃ q, Extension p q := by
  obtain ⟨j,hj,hm⟩ := exists_min_image (support p) p hs
  have hpos := mem_support.mp hj
  have hn : 0 < (1:ℝ)/(n+1:ℝ) := by positivity
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hpos hn)
  obtain ⟨hvj,hvn⟩ := lt_min_iff.mp hv'
  have hvh := hvj.trans_le (h.range j).2
  classical
  let q : Prob n := fun i => if i ∈ support p then p i else v
  have he (i) (hi : i ∈ support p) : p i = q i := (if_pos hi).symm
  have he' (i) (hi : i ∉ support p) : q i = v := if_neg hi
  have hl (i) (hi : i ∈ support p) (k) (hk : k ∉ support p) : q k < q i := by
    rw [he' _ hk,← he _ hi]
    exact hvj.trans_le (hm i hi)
  refine ⟨q,h,⟨?_,?_⟩,he,hl,?_⟩
  · intro i k hik
    by_cases e : i ∈ support p
    · by_cases f : k ∈ support p
      · rw [← he _ e,← he _ f];exact h.order hik
      exact (hl i e k f).le
    have f : k ∉ support p := fun hk =>
      e (mem_support.mpr ((mem_support.mp hk).trans_le (h.order hik)))
    rw [he' _ e,he' _ f]
  · intro i
    by_cases e : i ∈ support p
    · rw [← he _ e];exact ⟨mem_support.mp e,(h.range i).2⟩
    rw [he' _ e]; exact ⟨hv,hvh.le⟩
  intro i hi
  rw [odds,he' _ hi,lt_div_iff₀ hv]
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < n+1)] at hvn
  exact ⟨by linarith,hvh⟩
end PT
