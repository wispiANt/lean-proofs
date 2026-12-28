module

public import Joined.ChainInsertionCutoffBounds

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem inside_label_mem {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (i : Fin b.m) :
    insideLabel hm i ∈ initialSegment a.n b.m := mem_initialSegment.mpr i.isLt

private theorem outside_label_mem {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (i : Fin b.N) :
    outsideLabel hm i ∈ (initialSegment a.n b.m)ᶜ := by
  rw [mem_compl,mem_initialSegment]
  change ¬ b.m+i.val < b.m
  omega

private theorem ranked_label_map_inside {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) :
    (univ : Row b.m).map (insideLabel hm) = initialSegment a.n b.m := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inside_label_mem hm i
  · intro hx
    exact mem_map.mpr ⟨⟨x.val,mem_initialSegment.mp hx⟩,mem_univ _,Fin.ext rfl⟩

private theorem ranked_label_map_outside {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) :
    (univ : Row b.N).map (outsideLabel hm) = (initialSegment a.n b.m)ᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact outside_label_mem hm i
  · intro hx
    have h : b.m ≤ x.val := Nat.le_of_not_gt (fun H => (mem_compl.mp hx) (mem_initialSegment.mpr H))
    have hl : x.val-b.m < b.N := by
      change x.val-b.m < a.n-b.m
      have := x.isLt
      omega
    exact mem_map.mpr ⟨⟨x.val-b.m,hl⟩,mem_univ _,Fin.ext (by change b.m+(x.val-b.m)=x.val; omega)⟩

private theorem chain_zero_part_sizes {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N) :
    (((chainOfOrders o).row 0) ∩ initialSegment a.n b.m).card = b.K ∧
      (((chainOfOrders o).row 0) ∩ (initialSegment a.n b.m)ᶜ).card = b.g := by
  classical
  rw [chain_row_prefix hm]
  simp only [add_zero,sub_zero,Int.toNat_natCast]
  let I := initialSegment a.n b.m
  let A := (orderedPrefix o.1 b.K).map (insideLabel hm)
  let B := (orderedPrefix o.2 b.g).map (outsideLabel hm)
  have hA : A ⊆ I := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inside_label_mem hm i
  have hB : B ⊆ Iᶜ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact outside_label_mem hm i
  change ((A∪B) ∩ I).card = b.K ∧ ((A∪B) ∩ Iᶜ).card = b.g
  rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr hA,inter_eq_left.mpr hB,
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_left hB),
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hA),union_empty,empty_union]
  exact ⟨(card_map _).trans (prefix_permutation_card o.1 hK),
    (card_map _).trans (prefix_permutation_card o.2 hg)⟩

private theorem ordered_prefix_insert_presence {n k : ℕ} (x p : Fin (n+1))
    (u : Equiv.Perm (Fin n)) :
    x ∈ orderedPrefix (insertInOrder x p u) k ↔ p.val < k := by
  rw [orderedPrefix_mem]
  have H : (insertInOrder x p u).symm x = p := by
    apply (insertInOrder x p u).injective
    simp
  rw [H]

private theorem cast_label_sum {a m n : ℕ} (h : m = n) (I : Fin n ↪ Fin a) (c : Fin a → ℝ) :
    (∑ x : Fin m, c (((finCongr h).toEmbedding.trans I) x)) = ∑ x : Fin n, c (I x) := by
  subst n
  rfl

set_option maxHeartbeats 950000 in
open Classical in
private theorem cutoff_coefficient_inside {a : Parameters} {b : Split a} (M : ℕ) (L : ℤ)
    (f : ℤ → Test a.n) (hf : RankTests b M L f) (hK₀ : 0 < b.K) (hK : b.K < b.m)
    (hg : b.g ≤ b.N) (μ : ℝ) (c : Fin a.n → ℝ) (hProj : CutoffProjection b M f μ c)
    (x : Fin a.n) (hx : x.val < b.m) : -(M : ℝ)-M ≤ c x ∧ c x ≤ 1 := by
  classical
  let hm := hf.1
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show b.m ≠ 0 by omega)
  have hN : n+1 = b.m := hn.symm
  let x₀ : Fin (n+1) := (finCongr hN).symm ⟨x.val,hx⟩
  let I := (finCongr hN).toEmbedding.trans (insideLabel hm)
  let O := outsideLabel hm
  let P := initialSegment a.n b.m
  have hX : I x₀ = x := by
    change insideLabel hm (finCongr hN ((finCongr hN).symm ⟨x.val,hx⟩)) = x
    rw [Equiv.apply_symm_apply]
    rfl
  have hB (i : Fin (n+1)) (v : Equiv.Perm (Fin b.N)) : I i ∉ (orderedPrefix v b.g).map O := by
    intro h
    obtain ⟨j,_,H⟩ := mem_map.mp h
    exact (mem_compl.mp (outside_label_mem hm j)) (H.symm ▸ inside_label_mem hm ((finCongr hN) i))
  have hC : (∑ i, c (I i)) = 0 := by
    rw [cast_label_sum hN (insideLabel hm),← sum_map,ranked_label_map_inside]
    exact hProj.1.1
  let e := insideInsertionEquiv hN x₀
  have hP : P.card = b.m := card_initialSegment hm
  have hPresence (p : Fin b.m) (o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.N)) :
      x ∈ (chainOfOrders (e (p,o))).row 0 ↔ p.val < b.K := by
    rw [inside_insertion_row hN hm x₀ p o.1 o.2,← hX]
    simp only [prefixSplitRow,add_zero,sub_zero,Int.toNat_natCast,mem_union]
    change I x₀ ∈ (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm p) o.1) b.K).map I ∨
      I x₀ ∈ (orderedPrefix o.2 b.g).map O ↔ _
    rw [or_iff_left (hB x₀ o.2),mem_map',ordered_prefix_insert_presence]
    rfl
  have hZ (p q : Fin b.m) (hp : p.val < b.K) (hq : b.K ≤ q.val) :
      (∑ o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.N),
        (score c ((chainOfOrders (e (p,o))).row 0) - score c ((chainOfOrders (e (q,o))).row 0))) =
      (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin b.N)) : ℝ) *
        (b.m/((b.m : ℝ)-1))*c x := by
    simp_rw [e,inside_insertion_row hN hm,add_zero,sub_zero,Int.toNat_natCast,prefixSplitRow]
    have HH := score_insertion_average I (fun v => (orderedPrefix v b.g).map O) hB c hC x₀
      ((finCongr hN).symm p) ((finCongr hN).symm q) b.K hK₀ (by omega) hp hq
    rw [hX] at HH
    have hNum : ((n+1 : ℕ) : ℝ) = b.m := by exact_mod_cast hN
    rw [hNum] at HH
    exact HH
  have H := cutoff_coefficient_from_insertion P x (mem_initialSegment.mpr hx) hP (Or.inl rfl)
    hK₀ hK M f μ c hProj e (fun o => (chain_zero_part_sizes hm o hK.le hg).1) hPresence (-(M : ℝ)-M) 1
    (fun p q o hp hq => ⟨by
      have hL := (cutoff_rank_bounds M L f hf (e (p,o))).1
      have hU := (cutoff_rank_bounds M L f hf (e (q,o))).2
      linarith only [hL,hU],
      inside_insertion_cutoff_upper hN M L f hf x₀ p q (hp.le.trans hq) o.1 o.2⟩) hZ
  have hD : (0 : ℝ) < (b.m : ℝ)-1 := by
    have hh : (1 : ℝ) < b.m := by exact_mod_cast (show 1 < b.m by omega)
    linarith only [hh]
  have hS : (1 : ℝ) ≤ b.m/((b.m : ℝ)-1) := (le_div_iff₀ hD).mpr (by linarith)
  have hnM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  constructor
  · by_contra! h'
    have H' := mul_le_mul_of_nonpos_right hS (show c x ≤ 0 by linarith only [h',hnM])
    linarith only [H.1,H',h']
  · by_contra! h'
    have H' := mul_le_mul_of_nonneg_right hS (show 0 ≤ c x by linarith only [h'])
    linarith only [H.2,H',h']

set_option maxHeartbeats 950000 in
open Classical in
private theorem cutoff_coefficient_outside {a : Parameters} {b : Split a} (M : ℕ) (L : ℤ)
    (f : ℤ → Test a.n) (hf : RankTests b M L f) (hK : b.K ≤ b.m)
    (hg₀ : 0 < b.g) (hg : b.g < b.N) (μ : ℝ) (c : Fin a.n → ℝ) (hProj : CutoffProjection b M f μ c)
    (x : Fin a.n) (hx : b.m ≤ x.val) : -1 ≤ c x ∧ c x ≤ (M : ℝ)+M := by
  classical
  let hm := hf.1
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show b.N ≠ 0 by omega)
  have hN : n+1 = b.N := hn.symm
  let x₀ : Fin (n+1) := (finCongr hN).symm ⟨x.val-b.m,by
    change x.val-b.m < a.n-b.m
    have := x.isLt
    omega⟩
  let I := insideLabel hm
  let O := (finCongr hN).toEmbedding.trans (outsideLabel hm)
  let P := (initialSegment a.n b.m)ᶜ
  have hX : O x₀ = x := by
    apply Fin.ext
    change b.m + (finCongr hN ((finCongr hN).symm _) : ℕ) = _
    rw [Equiv.apply_symm_apply]
    change b.m+(x.val-b.m)=x.val
    omega
  have hB (i : Fin (n+1)) (v : Equiv.Perm (Fin b.m)) : O i ∉ (orderedPrefix v b.K).map I := by
    intro h
    obtain ⟨j,_,H⟩ := mem_map.mp h
    exact (mem_compl.mp (outside_label_mem hm ((finCongr hN) i))) (H ▸ inside_label_mem hm j)
  have hC : (∑ i, c (O i)) = 0 := by
    rw [cast_label_sum hN (outsideLabel hm),← sum_map,ranked_label_map_outside]
    exact hProj.1.2
  let e := outsideInsertionEquiv hN x₀
  have hP : P.card = b.N := by
    dsimp [P]
    rw [← ranked_label_map_outside hm,card_map,card_univ,Fintype.card_fin]
  have hPresence (p : Fin b.N) (o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m)) :
      x ∈ (chainOfOrders (e (p,o))).row 0 ↔ p.val < b.g := by
    rw [outside_insertion_row hN hm x₀ p o.1 o.2,← hX]
    simp only [prefixSplitRow,add_zero,sub_zero,Int.toNat_natCast,mem_union]
    change O x₀ ∈ (orderedPrefix o.2 b.K).map I ∨
      O x₀ ∈ (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm p) o.1) b.g).map O ↔ _
    rw [or_iff_right (hB x₀ o.2),mem_map',ordered_prefix_insert_presence]
    rfl
  have hZ (p q : Fin b.N) (hp : p.val < b.g) (hq : b.g ≤ q.val) :
      (∑ o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m),
        (score c ((chainOfOrders (e (p,o))).row 0) - score c ((chainOfOrders (e (q,o))).row 0))) =
      (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m)) : ℝ) *
        (b.N/((b.N : ℝ)-1))*c x := by
    simp_rw [e,outside_insertion_row hN hm,add_zero,sub_zero,Int.toNat_natCast,prefixSplitRow]
    have he (A : Row a.n) (B : Row a.n) : score c (A ∪ B) = score c (B ∪ A) :=
      congrArg (score c) (union_comm A B)
    have hL (o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m)) :
        score c ((orderedPrefix o.2 b.K).map I ∪
          (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm p) o.1) b.g).map O) =
        score c ((orderedPrefix (insertInOrder x₀ ((finCongr hN).symm p) o.1) b.g).map O ∪
          (orderedPrefix o.2 b.K).map I) := he _ _
    have hR (o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m)) :
        score c ((orderedPrefix o.2 b.K).map I ∪
          (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm q) o.1) b.g).map O) =
        score c ((orderedPrefix (insertInOrder x₀ ((finCongr hN).symm q) o.1) b.g).map O ∪
          (orderedPrefix o.2 b.K).map I) := he _ _
    change (∑ o : Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m),
      (score c ((orderedPrefix o.2 b.K).map I ∪
        (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm p) o.1) b.g).map O) -
       score c ((orderedPrefix o.2 b.K).map I ∪
        (orderedPrefix (insertInOrder x₀ ((finCongr hN).symm q) o.1) b.g).map O))) = _
    simp_rw [hL,hR]
    have HH := score_insertion_average O (fun v => (orderedPrefix v b.K).map I) hB c hC x₀
      ((finCongr hN).symm p) ((finCongr hN).symm q) b.g hg₀ (by omega) hp hq
    rw [hX] at HH
    have hNum : ((n+1 : ℕ) : ℝ) = b.N := by exact_mod_cast hN
    rw [hNum] at HH
    exact HH
  have H := cutoff_coefficient_from_insertion P x (mem_compl.mpr (fun H => Nat.not_lt_of_ge hx
    (mem_initialSegment.mp H))) hP (Or.inr rfl)
    hg₀ hg M f μ c hProj e (fun o => (chain_zero_part_sizes hm o hK hg.le).2) hPresence (-1) (M+M)
    (fun p q o hp hq => ⟨outside_insertion_cutoff_lower hN M L f hf x₀ p q (hp.le.trans hq) o.1 o.2,
      by
        have hU := (cutoff_rank_bounds M L f hf (e (p,o))).2
        have hL := (cutoff_rank_bounds M L f hf (e (q,o))).1
        linarith only [hL,hU]⟩) hZ
  have hD : (0 : ℝ) < (b.N : ℝ)-1 := by
    have hh : (1 : ℝ) < b.N := by exact_mod_cast (show 1 < b.N by omega)
    linarith only [hh]
  have hS : (1 : ℝ) ≤ b.N/((b.N : ℝ)-1) := (le_div_iff₀ hD).mpr (by linarith)
  have hnM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  constructor
  · by_contra! h'
    have H' := mul_le_mul_of_nonpos_right hS (show c x ≤ 0 by linarith only [h'])
    linarith only [H.1,H',h']
  · by_contra! h'
    have H' := mul_le_mul_of_nonneg_right hS (show 0 ≤ c x by linarith only [h',hnM])
    linarith only [H.2,H',h']

theorem cutoff_coefficients : Stmt_24_1 := by
  intro a b M L f hf hk₀ hk₁ hg₀ hg₁ μ c hProj
  have hI x hx := cutoff_coefficient_inside M L f hf hk₀ hk₁ hg₁.le μ c hProj x hx
  have hO x hx := cutoff_coefficient_outside M L f hf hk₁.le hg₀ hg₁ μ c hProj x hx
  refine ⟨cutoff_coefficients_monotone M L f hf hk₀ hk₁ hg₀ hg₁ μ c hProj,
    fun x hx => (hI x hx).2,fun x hx => (hO x hx).1,?_⟩
  intro x
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [abs_le]
  by_cases hx : x.val < b.m
  · obtain ⟨h₁,h₂⟩ := hI x hx
    constructor <;> linarith only [hm,h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := hO x (Nat.le_of_not_gt hx)
    constructor <;> linarith only [hm,h₁,h₂]

end WindowRanks
