module
public import Biclique.SeedData
@[expose] public section
namespace Biclique.Seed
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def safe (D : Finset T) := univ.filter (fun a => Disjoint (word a) D)
def overlap (D : Finset T) := ∑ t ∈ D, ∑ u ∈ D.erase t, (col u ∩ col t).card
theorem total (D : Finset T) (hd : D ⊆ pairs) :
    ∑ a : A, (word a ∩ D).card = D.card * 30 := by
  rw [inc univ D word col (fun _ _ => mem_col.symm)]
  simp only [inter_univ]
  rw [sum_congr (s₂ := D) (g := fun _ => 30) rfl (fun t h => col_p t (hd h))]
  simp
theorem overlap_eq (D : Finset T) : overlap D =
    ∑ a : A, (word a ∩ D).card * ((word a ∩ D).card - 1) := by
  unfold overlap
  have h (t : T) : ∑ u ∈ D.erase t, (col u ∩ col t).card =
      ∑ a : A, if t ∈ word a then (word a ∩ (D.erase t)).card else 0 := by
    rw [inc _ _ col word (fun _ _ => mem_col)]
    simp_rw [← mem_col]
    rw [sum_ite_mem, univ_inter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have g : ∀ t ∈ D, (if t ∈ word a then (word a ∩ D.erase t).card else 0) =
      if t ∈ word a then (word a ∩ D).card - 1 else 0 := by
    intro t ht
    split
    next h =>
      have e : word a ∩ D.erase t = (word a ∩ D).erase t := by ext; simp; grind
      rw [e, card_erase_of_mem (mem_inter.mpr ⟨h,ht⟩)]
    next => rfl
  rw [sum_congr rfl g, sum_ite_mem, inter_comm D, sum_const, smul_eq_mul]
theorem survive (D J : Finset T) (hd : D ⊆ pairs) (hj : J ⊆ priv) :
    630 + overlap D ≤ 3*(safe (D ∪ J)).card + 90*D.card + 45*J.card := by
  have h : ∀ a : A, 3 + (word a ∩ D).card * ((word a ∩ D).card - 1) ≤
      3*(if Disjoint (word a) D then 1 else 0) + 3*(word a ∩ D).card := by
    intro a
    have l := card_le_card (inter_subset_inter (Subset.refl (word a)) hd)
    rw [(word_ok a).1] at l
    split
    · generalize (word a ∩ D).card = n at *; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
    next h =>
      have : (word a ∩ D).card ≠ 0 := by simpa [disjoint_iff_inter_eq_empty] using h
      generalize (word a ∩ D).card = n at *; have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl|rfl|rfl <;> decide
  have g := sum_le_sum (s := univ) (fun a _ => h a)
  simp only [sum_add_distrib, ← mul_sum, ← overlap_eq, total D hd, sum_boole,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_id] at g
  have sub : safe D ⊆ safe (D ∪ J) ∪ J.biUnion col := by
    intro a ha
    simp only [safe, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_col,
      disjoint_left] at ha ⊢
    grind
  have l := (card_le_card sub).trans (card_union_le _ _)
  have b := card_biUnion_le (s := J) (t := col)
  rw [sum_congr (s₂ := J) (g := fun _ => 15) rfl (fun t ht => col_j t (hj ht)), sum_const,
    smul_eq_mul] at b
  unfold safe at *
  omega

theorem deg_overlap (D : Finset T) (hd : D ⊆ pairs) (m : ℕ)
    (hm : ∀ i, (D ∩ star i).card ≤ m) :
    D.card * (6*D.card + 6) ≤ D.card * (12*m) + overlap D := by
  have g (t : T) (ht : t ∈ D) :
      6*D.card + 6 ≤ 12*m + ∑ u ∈ D.erase t, (col u ∩ col t).card := by
    have h (u : T) (hu : u ∈ D) : 6 + (if t = u then 6 else 0) ≤
        6*(pts u ∩ pts t).card + (if t = u then 0 else (col u ∩ col t).card) := by
      by_cases e : t = u
      · subst t; simp [pt_len u (hd hu)]
      rw [ite_eq_right e, ite_eq_right e]
      by_cases d : apart u t
      · rw [joint u (hd hu) t (hd ht) d]; omega
      unfold apart at d
      omega
    have l := sum_le_sum h
    simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, ite_eq_left ht, ← mul_sum] at l
    have a := sum_le_sum (s := pts t) (fun i _ => hm i)
    simp only [inter_comm D, sum_const, smul_eq_mul, pt_len t (hd ht)] at a
    rw [inc D (pts t) pts star (fun _ _ => mem_star.symm)] at l
    have r := add_sum_erase D (fun u => if t = u then 0 else (col u ∩ col t).card) ht
    simp only [↓reduceIte, zero_add] at r
    rw [← r, sum_congr (s₂ := D.erase t) (g := fun u => (col u ∩ col t).card) rfl
      (fun u hu => ite_eq_right (mem_erase.mp hu).1.symm)] at l
    omega
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, overlap, Nat.mul_add] using sum_le_sum g

theorem zero_overlap (D : Finset T) (hd : D ⊆ pairs) (h : overlap D = 0)
    (i : P) (hi : 3 ≤ (D ∩ star i).card) : D ⊆ star i := by
  intro t ht
  by_contra hn
  have sub : D ∩ star i ⊆ (star i ∩ pairs).filter fun u => ¬apart t u := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_inter.mp hu
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hd hu⟩,fun e => ?_⟩
    have g := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h u hu
    have l := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp g t
      (mem_erase.mpr ⟨by rintro rfl; contradiction,ht⟩)
    rw [joint t (hd ht) u (hd hu) e] at l
    contradiction
  exact absurd (card_le_card sub |>.trans (outside i t (hd ht) (mt mem_star.mpr hn))) (by omega)

theorem expose (D J : Finset T) (hd : D ⊆ pairs) (hj : J ⊆ priv)
    (t : T) (ht : t ∈ priv) (hn : t ∉ J) (i : P) (hi : i ∈ pts t) :
    15 + 3*(D ∩ star i).card ≤ (col t ∩ safe (D ∪ J)).card + 3*D.card := by
  have h : col t ⊆ (col t ∩ safe (D ∪ J)) ∪
      ((D \ star i).biUnion fun u => col t ∩ col u) := by
    intro a ha
    by_cases g : Disjoint (word a) (D ∪ J)
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp g
    have ne : t ≠ u := by
      rintro rfl
      exact (mem_union.mp hu').elim (fun h => disjoint_left.mp dp (hd h) ht) hn
    have sep (S : Finset T) (hs : (word a ∩ S).card = 1) (ts : t ∈ S) : u ∉ S := by
      intro us
      obtain ⟨v,hv⟩ := card_eq_one.mp hs
      have a1 := mem_inter.mpr ⟨mem_col.mp ha,ts⟩
      have a2 := mem_inter.mpr ⟨hu,us⟩
      rw [hv, mem_singleton] at a1 a2
      exact ne (a1.trans a2.symm)
    have hD := (mem_union.mp hu').resolve_right (fun h => sep priv (word_ok a).2.1 ht (hj h))
    refine mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨hD,?_⟩,mem_inter.mpr ⟨ha,mem_col.mpr hu⟩⟩)
    exact sep _ ((word_ok a).2.2 i) (mem_star.mpr hi)
  have l := (card_le_card h).trans (card_union_le _ _)
  rw [col_j t ht] at l
  have r := card_biUnion_le (s := D \ star i) (t := fun u => col t ∩ col u)
  have b := r.trans (sum_le_sum (g := fun _ => 3) (by
    intro u hu
    rw [local_count t ht u (hd (mem_sdiff.mp hu).1)]
    split <;> decide))
  rw [sum_const, smul_eq_mul] at b
  have := card_sdiff_add_card_inter D (star i)
  omega
end Biclique.Seed
