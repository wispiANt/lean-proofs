module

public import ArStar.Branch
public import ArStar.Profile

@[expose] public section

/-! From the search to the inequality for one cyclic order. -/

namespace ArStar

open Finset

lemma dist_pos {n : ℕ} (s t : Fin n) : dist' n s.val t.val = pos s t := rfl

lemma dist_shift {n : ℕ} (r s t : Fin n) : dist' n (pos r s) (pos r t) = pos s t := by
  have h1 := pos_add r s t
  have := pos_lt r s; have := pos_lt r t; have := pos_lt s t
  unfold dist'; split_ifs <;> omega

lemma disjoint_of_pos {n : ℕ} {s t : Fin n} {a e : ℕ} (ha : 1 ≤ a) (h1 : a ≤ pos s t) (h2 : e ≤ pos t s) :
    Disjoint (arc s a) (arc t e) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_arc] at hx hx'
  have e1 := pos_add s t x; have e2 := pos_add t s x; have e3 := pos_add s t s
  rw [pos_self] at e3
  have := pos_lt t x; have := pos_lt s x
  omega

lemma subset_of_pos {n : ℕ} {s t : Fin n} {a e : ℕ} (h : pos t s + a ≤ e) : arc s a ⊆ arc t e := by
  intro x hx
  rw [mem_arc] at hx ⊢
  have := pos_add t s x
  omega

theorem perCycle_of_runs {k tot fuel D : ℕ} (hk : 3 ≤ k) (hD : 0 < D) {g : ℚ} {w : ℕ → ℕ} {c : ℕ → ℚ}
    {pd pn : ℕ → ℕ → ℕ} (hw : ∀ a, 2 ≤ a → a < k → (w a : ℚ) = c a * (D * (2 * k + 1).choose a))
    (hwk : (w k : ℚ) = g * (D * (2 * k + 1).choose k))
    (h : runs (2 * k + 1) k tot fuel w pd pn (k * w k) = true) :
    PerCycleW tot k g c (fun a e => (pd a e : ℚ) / (D * (2 * k + 1)))
      (fun a e => (pn a e : ℚ) / (D * (2 * k + 1))) := by
  classical
  intro J A hJ hA hdis hnes
  obtain ⟨n, hn⟩ : ∃ n, 2 * k + 1 = n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := exists_start J A (fun j hj => (hA j hj).1) (by omega)
  have hDq : (0 : ℚ) < D * (2 * k + 1) := by positivity
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp only [filter_empty, sum_empty, empty_product, mul_zero, add_zero]
    have h1 : 0 ≤ g := by
      by_contra hg
      push Not at hg
      have h2 : (0 : ℚ) < D * (2 * k + 1).choose k := by
        have := Nat.choose_pos (show k ≤ 2 * k + 1 by omega); positivity
      have h3 : (0 : ℚ) ≤ w k := by positivity
      nlinarith
    positivity
  obtain ⟨j0, hj0, hmax⟩ := exists_max_image J (fun j => (A j).card) hne
  let q : ℕ → Ar := fun j => ((A j).card, pos (s j0) (s j))
  have hinj : Set.InjOn q J := by
    intro i hi j hj hq
    rw [mem_coe] at hi hj
    by_contra hij
    have h1 : (A i).card = (A j).card := congrArg Prod.fst hq
    have h2 : s i = s j := pos_inj (congrArg Prod.snd hq)
    have h3 : A i = A j := by rw [hs i hi, hs j hj, h1, h2]
    have := (hA i hi).2.1
    rcases before_or (R := A) hij with hb | hb
    · have := hnes i hi j hj hb h3.le; omega
    · have := hnes j hj i hi hb h3.ge; omega
  let L : ℕ → ℕ → ℚ := fun i j =>
    (if before A i j ∧ Disjoint (A i) (A j) then (pd (A i).card (A j).card : ℚ) / (D * (2 * k + 1)) else 0) +
    (if before A i j ∧ A i ⊆ A j then (pn (A i).card (A j).card : ℚ) / (D * (2 * k + 1)) else 0)
  have hL0 : ∀ i j, 0 ≤ L i j := by
    intro i j; simp only [L]; split_ifs <;> positivity
  have hpair : ∀ i ∈ J, ∀ j ∈ J, before A i j → penal (2 * k + 1) pd pn (q i) (q j) ≠ none ∧
      (pval (2 * k + 1) pd pn (q i) (q j) : ℚ) / (D * (2 * k + 1)) ≤ L i j := by
    intro i hi j hj hb
    have a1 := (hA i hi).2; have a2 := (hA j hj).2
    have hle : (A i).card ≤ (A j).card := by unfold before at hb; omega
    have hd1 : (A i).card ≤ pos (s i) (s j) → (A j).card ≤ pos (s j) (s i) → Disjoint (A i) (A j) := by
      intro h1 h2
      rw [hs i hi, hs j hj]; exact disjoint_of_pos (by omega) h1 h2
    have hd2 : pos (s j) (s i) + (A i).card ≤ (A j).card → A i ⊆ A j := by
      intro h1
      rw [hs i hi, hs j hj]; exact subset_of_pos h1
    have hd3 : pos (s i) (s j) + (A j).card ≤ (A i).card → A i ⊆ A j := by
      intro h1
      have h2 : A j ⊆ A i := by rw [hs i hi, hs j hj]; exact subset_of_pos h1
      exact (eq_of_subset_of_card_le h2 hle).ge
    have b1 := hdis i hi j hj hb
    have b2 := hnes i hi j hj hb
    unfold pval penal
    simp only [q, dist_shift]
    by_cases c1 : (A i).card ≤ pos (s i) (s j) ∧ (A j).card ≤ pos (s j) (s i)
    · have hdj := hd1 c1.1 c1.2
      rw [ite_eq_left c1, ite_eq_left hle, ite_eq_left (b1 hdj)]
      refine ⟨by simp, ?_⟩
      simp only [L, hb, hdj, true_and, Option.getD_some, ite_true]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> positivity
    · rw [ite_eq_right c1]
      by_cases c2 : pos (s j) (s i) + (A i).card ≤ (A j).card
      · have hss := hd2 c2
        rw [ite_eq_left c2, ite_eq_left (b2 hss)]
        refine ⟨by simp, ?_⟩
        simp only [L, hb, hss, true_and, Option.getD_some, ite_true]
        refine le_add_of_nonneg_left ?_
        split_ifs <;> positivity
      · rw [ite_eq_right c2]
        by_cases c3 : pos (s i) (s j) + (A j).card ≤ (A i).card
        · have := b2 (hd3 c3); omega
        · rw [ite_eq_right c3]
          refine ⟨by simp, ?_⟩
          simp only [Option.getD_some, Nat.cast_zero, zero_div]
          exact hL0 i j
  have hqs : ∀ j ∈ J, 1 ≤ (q j).1 ∧ (q j).2 < 2 * k + 1 := by
    intro j hj; have := (hA j hj).2.1; exact ⟨by simp only [q]; omega, pos_lt _ _⟩
  have hpair2 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → penal (2 * k + 1) pd pn (q i) (q j) ≠ none ∧
      (pval (2 * k + 1) pd pn (q i) (q j) : ℚ) / (D * (2 * k + 1)) ≤ L i j + L j i := by
    intro i hi j hj hij
    have hq : q i ≠ q j := fun h => hij (hinj hi hj h)
    have hsy := penal_symm (pd := pd) (pn := pn) (hqs i hi).1 (hqs j hj).1 hq (hqs i hi).2 (hqs j hj).2
    rcases before_or (R := A) hij with hb | hb
    · obtain ⟨c1, c2⟩ := hpair i hi j hj hb
      exact ⟨c1, c2.trans (le_add_of_nonneg_right (hL0 _ _))⟩
    · obtain ⟨c1, c2⟩ := hpair j hj i hi hb
      refine ⟨hsy ▸ c1, ?_⟩
      unfold pval at c2 ⊢
      rw [hsy]
      exact c2.trans (le_add_of_nonneg_left (hL0 _ _))
  have key := runs_sound h (J.image q) (by rw [card_image_of_injOn hinj]; exact hJ)
    (by
      intro p hp; obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      exact ⟨(hA j hj).2.1, (hA j hj).2.2, (hqs j hj).2⟩)
    (by
      intro p hp hpm; left
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      have h1 := hpm (q j0) (mem_image_of_mem q hj0)
      have h2 := hmax j hj
      refine mem_image.2 ⟨j0, hj0, ?_⟩
      simp only [q, pos_self] at h1 ⊢
      rw [le_antisymm h1 h2])
    (by
      intro p hp p' hp' hpp
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hp'
      exact (hpair2 i hi j hj (fun h => hpp (by rw [h]))).1)
  rw [sum_image hinj, sum_image hinj] at key
  have e1 : ∀ i ∈ J, ∑ p ∈ (J.image q).erase (q i), pval (2 * k + 1) pd pn (q i) p =
      ∑ j ∈ J.erase i, pval (2 * k + 1) pd pn (q i) (q j) := by
    intro i hi
    have : (J.image q).erase (q i) = (J.erase i).image q := by
      ext p
      simp only [mem_erase, mem_image]
      constructor
      · rintro ⟨h1, j, hj, rfl⟩; exact ⟨j, ⟨fun h => h1 (by rw [h]), hj⟩, rfl⟩
      · rintro ⟨j, ⟨h1, hj⟩, rfl⟩; exact ⟨fun h => h1 (hinj hj hi h), j, hj, rfl⟩
    rw [this, sum_image (hinj.mono (by simpa using erase_subset _ _))]
  rw [sum_congr rfl e1] at key
  have key' : 2 * ∑ j ∈ J, (w (A j).card : ℚ) ≤ 2 * (k * w k) +
      ∑ i ∈ J, ∑ j ∈ J.erase i, (pval (2 * k + 1) pd pn (q i) (q j) : ℚ) := by exact_mod_cast key
  have e2 : ∑ i ∈ J, ∑ j ∈ J.erase i, (pval (2 * k + 1) pd pn (q i) (q j) : ℚ) ≤
      (D * (2 * k + 1)) * (2 * ∑ i ∈ J, ∑ j ∈ J, L i j) := by
    calc _ ≤ ∑ i ∈ J, ∑ j ∈ J.erase i, (D * (2 * k + 1)) * (L i j + L j i) := by
          refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
          obtain ⟨h1, h2⟩ := mem_erase.1 hj
          have := (hpair2 i hi j h2 h1.symm).2
          rw [div_le_iff₀ hDq] at this; linarith
      _ ≤ ∑ i ∈ J, ∑ j ∈ J, (D * (2 * k + 1)) * (L i j + L j i) := by
          refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => ?_
          have := hL0 i j; have := hL0 j i; positivity
      _ = _ := by
          simp only [← mul_sum, sum_add_distrib]
          rw [sum_comm (f := fun i j => L j i)]; ring
  have e3 : ∑ i ∈ J, ∑ j ∈ J, L i j =
      ∑ p ∈ J ×ˢ J with before A p.1 p.2 ∧ Disjoint (A p.1) (A p.2),
        (pd (A p.1).card (A p.2).card : ℚ) / (D * (2 * k + 1)) +
      ∑ p ∈ J ×ˢ J with before A p.1 p.2 ∧ A p.1 ⊆ A p.2,
        (pn (A p.1).card (A p.2).card : ℚ) / (D * (2 * k + 1)) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib, sum_product]
  have e4 : (D * (2 * (k : ℚ) + 1)) * (∑ j ∈ J with (A j).card < k, c (A j).card * wt k (A j).card +
      g * ∑ j ∈ J with (A j).card = k, wt k k) = ∑ j ∈ J, (w (A j).card : ℚ) := by
    rw [mul_sum (a := g), sum_filter, sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨-, b1, b2⟩ := hA j hj
    have h2 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    by_cases h1 : (A j).card < k
    · have h3 : (A j).card ≠ k := by omega
      rw [ite_eq_left h1, ite_eq_right h3, hw _ b1 h1]
      unfold wt; push_cast; field_simp; ring
    · have h3 : (A j).card = k := by omega
      rw [ite_eq_right h1, ite_eq_left h3, h3, hwk]
      unfold wt; field_simp; ring
  have e5 : (k : ℚ) * w k = (D * (2 * (k : ℚ) + 1)) * (g * (2 * k).choose (k + 1)) := by
    have h1 := wt_top (k := k) (by omega)
    unfold wt at h1
    have hkq : (k : ℚ) ≠ 0 := by have : 0 < k := by omega
                                 positivity
    have h2 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff h2 hkq] at h1
    rw [hwk]
    linear_combination g * D * h1
  rw [← e4, e5] at key'
  refine le_of_mul_le_mul_left ?_ hDq
  rw [add_assoc, ← e3]
  linarith

end ArStar
