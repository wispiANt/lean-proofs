module

public import Joined.TaggedRankCounting

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem rank_tagged_outside_counts {a : Parameters} (b : Split a)
    (k l : ℕ) (hkl : k+l = a.d) (x : Fin a.n) (hx : b.m ≤ x.val) :
    let I := initialSegment a.n b.m
    let S := (b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X)
    S.card = (I.powersetCard k).card * ((Iᶜ.powersetCard l).filter (fun X => x ∈ X)).card := by
  intro I S
  have hxI : x ∉ I := by simpa [I,mem_initialSegment] using not_lt.mpr hx
  have H := rank_count_separated b k l hkl (fun _ => True) (fun X => x ∈ X) (fun X => x ∈ X)
    (fun X hX Y _ => by
      have hxX : x ∉ X := fun h => hxI ((mem_powersetCard.mp hX).1 h)
      simp [hxX])
  simpa [S,I] using H

theorem tagged_outside_hits_inside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+l = a.d) (x y : Fin a.n) (hx : b.m ≤ x.val) (hy : y.val < b.m) :
    let S := (b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X)
    b.m*(S.filter (fun X => y ∈ X)).card = k*S.card := by
  intro S
  let I := initialSegment a.n b.m
  have hyI : y ∈ I := mem_initialSegment.mpr hy
  have hxI : x ∉ I := by simpa [I,mem_initialSegment] using not_lt.mpr hx
  have H := rank_count_separated b k l hkl (fun X => y ∈ X) (fun X => x ∈ X)
    (fun X => x ∈ X ∧ y ∈ X) (fun X hX Y hY => by
      have hxX : x ∉ X := fun h => hxI ((mem_powersetCard.mp hX).1 h)
      have hyY : y ∉ Y := fun h => mem_compl.mp ((mem_powersetCard.mp hY).1 h) hyI
      simp [hxX,hyY,and_comm])
  change ((b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X ∧ y ∈ X)).card =
    ((I.powersetCard k).filter (fun X => y ∈ X)).card *
      ((Iᶜ.powersetCard l).filter (fun X => x ∈ X)).card at H
  have hC := slice_tagged_count I k y hyI
  rw [show I.card = b.m from card_initialSegment hm] at hC
  have hS := rank_tagged_outside_counts b k l hkl x hx
  change S.card = (I.powersetCard k).card *
    ((Iᶜ.powersetCard l).filter (fun X => x ∈ X)).card at hS
  rw [show S.filter (fun X => y ∈ X) =
    (b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X ∧ y ∈ X) by simp [S,filter_filter],
    H,hS,← Nat.mul_assoc,← Nat.mul_assoc,hC]

theorem tagged_outside_hits_outside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+(l+1) = a.d) (x y : Fin a.n) (hx : b.m ≤ x.val)
    (hy : b.m ≤ y.val) (hxy : x ≠ y) :
    let S := (b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X)
    (b.N-1)*(S.filter (fun X => y ∈ X)).card = l*S.card := by
  intro S
  let I := initialSegment a.n b.m
  have hyI : y ∉ I := by simpa [I,mem_initialSegment] using not_lt.mpr hy
  have hxI : x ∉ I := by simpa [I,mem_initialSegment] using not_lt.mpr hx
  have H := rank_count_separated b k (l+1) hkl (fun _ => True)
    (fun X => x ∈ X ∧ y ∈ X) (fun X => x ∈ X ∧ y ∈ X) (fun X hX Y _ => by
      have hxX : x ∉ X := fun h => hxI ((mem_powersetCard.mp hX).1 h)
      have hyX : y ∉ X := fun h => hyI ((mem_powersetCard.mp hX).1 h)
      simp [hxX,hyX])
  simp only [filter_true] at H
  change ((b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X ∧ y ∈ X)).card =
    (I.powersetCard k).card *
      ((Iᶜ.powersetCard (l+1)).filter (fun X => x ∈ X ∧ y ∈ X)).card at H
  have hC := slice_double_tagged_count Iᶜ l x y (mem_compl.mpr hxI) (mem_compl.mpr hyI) hxy
  have hN : Iᶜ.card = b.N := by
    rw [card_compl,Fintype.card_fin,show I.card = b.m from card_initialSegment hm]
    rfl
  rw [hN] at hC
  have hS := rank_tagged_outside_counts b k (l+1) hkl x hx
  change S.card = (I.powersetCard k).card *
    ((Iᶜ.powersetCard (l+1)).filter (fun X => x ∈ X)).card at hS
  rw [show S.filter (fun X => y ∈ X) =
    (b.rank ((k : ℤ)-b.K)).filter (fun X => x ∈ X ∧ y ∈ X) by simp [S,filter_filter],
    H,hS,Nat.mul_left_comm,Nat.mul_left_comm l,hC]

/-- The moved interval produces the same tagged rows once it is avoided. -/
theorem tagged_ranks_agree_avoiding_moved {a : Parameters} (m K moved : ℕ)
    (j : ℤ) (x : Fin a.n) :
    let B := initialSegment a.n (m+moved) \ initialSegment a.n m
    (((⟨m,K⟩ : Split a).rank j).filter (fun X => x ∈ X)).filter (Disjoint · B) =
      (((⟨m+moved,K⟩ : Split a).rank j).filter (fun X => x ∈ X)).filter (Disjoint · B) := by
  intro B
  have H := ranks_agree_avoiding_moved (a := a) m K moved j
  change ((⟨m,K⟩ : Split a).rank j).filter (Disjoint · B) =
    ((⟨m+moved,K⟩ : Split a).rank j).filter (Disjoint · B) at H
  calc
    _ = (((⟨m,K⟩ : Split a).rank j).filter (Disjoint · B)).filter (fun X => x ∈ X) :=
      filter_comm _ _ _
    _ = (((⟨m+moved,K⟩ : Split a).rank j).filter (Disjoint · B)).filter (fun X => x ∈ X) :=
      congrArg (filter (fun X => x ∈ X)) H
    _ = _ := filter_comm _ _ _

/-- The common avoiding rank is nonempty even when the outside tag is
prescribed. -/
theorem tagged_common_avoiding_nonempty {a : Parameters} (m K moved k l : ℕ)
    (hm : m+ moved ≤ a.n) (hk : k ≤ m) (hl : l+1 ≤ a.n-(m+moved))
    (hkl : k+(l+1) = a.d) (x : Fin a.n) (hx : m+moved ≤ x.val) :
    let B := initialSegment a.n (m+moved) \ initialSegment a.n m
    ((((⟨m,K⟩ : Split a).rank ((k : ℤ)-K)).filter (fun X => x ∈ X)).filter (Disjoint · B)).Nonempty := by
  classical
  intro B
  let I := initialSegment a.n m
  let J := initialSegment a.n (m+moved)
  let O := Jᶜ
  have hI : I.card = m := card_initialSegment (by omega)
  have hO : O.card = a.n-(m+moved) := by rw [card_compl,card_initialSegment hm,Fintype.card_fin]
  have hxO : x ∈ O := mem_compl.mpr (fun h => (not_lt.mpr hx) (mem_initialSegment.mp h))
  have hIO : I ⊆ J := fun z hz => mem_initialSegment.mpr ((mem_initialSegment.mp hz).trans_le (by omega))
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show k ≤ I.card by rwa [hI])
  obtain ⟨C,hC⟩ := powersetCard_nonempty.mpr (show l ≤ (O.erase x).card by rw [card_erase_of_mem hxO,hO]; omega)
  let C' := insert x C
  obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hCs,hCc⟩ := mem_powersetCard.mp hC
  have hc' : C' ⊆ O := insert_subset hxO (hCs.trans (erase_subset _ _))
  have hcCard : C'.card = l+1 := by
    rw [show C' = insert x C by rfl,card_insert_of_notMem (fun h => (notMem_erase _ _) (hCs h)),hCc]
  have hdi : Disjoint A C' := disjoint_compl_right.mono (hAs.trans hIO) hc'
  refine ⟨A ∪ C',mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_slice.mpr ?_,?_⟩,
    mem_union_right _ (mem_insert_self _ _)⟩,?_⟩⟩
  · rw [card_union_of_disjoint hdi,hAc,hcCard,hkl]
  · have he : (A ∪ C') ∩ I = A := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hAs,
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono hc' hIO),union_empty]
    change (((A ∪ C') ∩ I).card : ℤ)-K = _
    rw [he,hAc]
  · apply disjoint_left.mpr
    intro z hz hB
    rcases mem_union.mp hz with hz | hz
    · exact (mem_sdiff.mp hB).2 (hAs hz)
    · exact (mem_compl.mp (hc' hz)) (mem_sdiff.mp hB).1

/-- The conditional probability at a surviving outside label changes
by at most the probability of meeting the moved interval in the two
tagged rank samples. -/
theorem tagged_rank_move_error {a : Parameters} (m K moved k l : ℕ)
    (hm : m+moved ≤ a.n) (hk : k ≤ m) (hl : l+1 ≤ a.n-(m+moved))
    (hp : 1 < a.n-m) (hq : 0 < m+moved)
    (hkl : k+(l+1) = a.d) (x : Fin a.n) (hx : m+moved ≤ x.val)
    (D : Family a.n) :
    let p : Split a := ⟨m,K⟩
    let q : Split a := ⟨m+moved,K⟩
    |rankLink p D ((k : ℤ)-K) x - rankLink q D ((k : ℤ)-K) x| ≤
      (moved : ℝ)*((l : ℝ)/(p.N-1 : ℕ)+(k : ℝ)/q.m) := by
  classical
  intro p q
  let j := (k : ℤ)-K
  let S := (p.rank j).filter (fun X => x ∈ X)
  let T := (q.rank j).filter (fun X => x ∈ X)
  let B := initialSegment a.n (m+moved) \ initialSegment a.n m
  have hEq : S.filter (Disjoint · B) = T.filter (Disjoint · B) :=
    tagged_ranks_agree_avoiding_moved m K moved j x
  have hne : (S.filter (Disjoint · B)).Nonempty :=
    tagged_common_avoiding_nonempty m K moved k l hm hk hl hkl x hx
  have hS : (0 : ℝ) < S.card := by exact_mod_cast (hne.mono (filter_subset _ _)).card_pos
  have hT : (0 : ℝ) < T.card := by
    exact_mod_cast ((hEq ▸ hne).mono (filter_subset _ _)).card_pos
  have hOld : (0 : ℝ) < (p.N-1 : ℕ) := by exact_mod_cast (show 0 < p.N-1 by change 0 < a.n-m-1; omega)
  have hNew : (0 : ℝ) < q.m := by exact_mod_cast hq
  have hB : B.card = moved := by
    have hI : initialSegment a.n m ⊆ initialSegment a.n (m+moved) :=
      fun z hz => mem_initialSegment.mpr ((mem_initialSegment.mp hz).trans_le (Nat.le_add_right _ _))
    rw [show B = initialSegment a.n (m+moved) \ initialSegment a.n m from rfl,
      card_sdiff_of_subset hI,card_initialSegment hm,card_initialSegment (by omega)]
    omega
  have h₁ (y : Fin a.n) (hy : y ∈ B) :
      ((S.filter (fun X => y ∈ X)).card : ℝ) = (l : ℝ)/(p.N-1 : ℕ)*S.card := by
    have hy₀ : m ≤ y.val := by
      have H : ¬ y.val < m := by simpa [mem_initialSegment] using (mem_sdiff.mp hy).2
      omega
    have hy₁ : y.val < m+moved := mem_initialSegment.mp (mem_sdiff.mp hy).1
    have hxy : x ≠ y := fun H => (not_lt.mpr hx) (H ▸ hy₁)
    have H := tagged_outside_hits_outside p (show p.m ≤ a.n by change m ≤ a.n; omega)
      k l hkl x y (show p.m ≤ x.val by change m ≤ x.val; omega) hy₀ hxy
    have H' : ((p.N-1 : ℕ) : ℝ)*(S.filter (fun X => y ∈ X)).card = (l : ℝ)*S.card := by
      change (p.N-1)*(S.filter (fun X => y ∈ X)).card = l*S.card at H
      simpa only [Nat.cast_mul] using congrArg (fun v : ℕ => (v : ℝ)) H
    apply mul_left_cancel₀ hOld.ne'
    rw [H',← mul_assoc,mul_div_cancel₀ _ hOld.ne']
  have h₂ (y : Fin a.n) (hy : y ∈ B) :
      ((T.filter (fun X => y ∈ X)).card : ℝ) = (k : ℝ)/q.m*T.card := by
    have H := tagged_outside_hits_inside q hm k (l+1) hkl x y hx
      (mem_initialSegment.mp (mem_sdiff.mp hy).1)
    have H' : (q.m : ℝ)*(T.filter (fun X => y ∈ X)).card = (k : ℝ)*T.card := by
      change q.m*(T.filter (fun X => y ∈ X)).card = k*T.card at H
      simpa only [Nat.cast_mul] using congrArg (fun v : ℕ => (v : ℝ)) H
    apply mul_left_cancel₀ hNew.ne'
    rw [H',← mul_assoc,mul_div_cancel₀ _ hNew.ne']
  have H := density_error_of_common_avoidance S T B hEq hne (· ∈ D)
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hB,
    ← mul_assoc,← mul_assoc,mul_div_cancel_right₀ _ hS.ne',mul_div_cancel_right₀ _ hT.ne',← mul_add] at H
  simpa [rankLink,density,S,T,j,filter_filter] using H

end WindowRanks
