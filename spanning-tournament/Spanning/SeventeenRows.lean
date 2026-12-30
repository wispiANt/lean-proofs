module

public import Spanning.SeventeenFiveCount

@[expose] public section
namespace Spanning.Seventeen
open Classical
variable {n : Nat} {T D : Digraph n} {A B C F H X Y R : List (Fin n)}

theorem equality_rows (d : Semicomplete D) (h : Strong D 33) (m : Minimum T D)
    (b : Bad 17 T X Y) (eq : X.length = 5)
    (nr : R.Nodup) (na : A.Nodup) (nb : B.Nodup) (_nc : C.Nodup)
    (nf : F.Nodup) (nh : H.Nodup) (fb : F ⊆ B) (hb : H ⊆ B)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ 18)
    (strict : ∀ i ∈ F, 2 ≤ entries T Y i → indeg T i ≤ 17)
    (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i)
    (total : (A.map (entries T R)).sum + (B.map (entries T R)).sum +
        (C.map (entries T R)).sum = (R.map (entries T R)).sum)
    (la : A.length = 5) (lb : B.length = 17) (lf : F.length = 13) (lh : H.length = 17)
    (cases : (C.length = 10 ∧ R.length = 32) ∨ (C.length = 11 ∧ R.length = 33)) :
    C.length = 11 ∧ X ⊆ R ∧ (∀ z ∈ C, indeg T z = 18 ∧ ∀ i ∈ X, T z i) ∧
      ∀ i ∈ R, (i ∈ C ∨ (i ∈ B ∧ 2 ≤ entries T Y i)) → ∀ j ∈ R, T i j → D j i := by
  have xa := all_mem na b.nx (fun i ia => ((ma i).mp ia).2) (by omega)
  have xr : X ⊆ R := fun i ix => ((ma i).mp (xa ix)).1
  have cr : C ⊆ R := fun i ic => ((mc i).mp ic).1
  have br : B ⊆ R := fun i ib => ((mb i).mp ib).1
  have row (i) (ir : i ∈ R) : entries T R i + 34 ≤ indeg T i + R.length := by
    have := (retained_row (k := 17) (by decide) d h m.1 nr na
      (fun j ja => ((ma j).mp ja).1) closed i ir).1
    omega
  have flat (S : List (Fin n)) (sr : S ⊆ R) :
      (S.map (entries T R)).sum ≤ (R.length-16)*S.length ∧
      ((R.length-16)*S.length ≤ (S.map (entries T R)).sum →
        ∀ i ∈ S, entries T R i = R.length-16) := by
    have le (i) (is' : i ∈ S) : entries T R i ≤ (fun _ : Fin n => R.length-16) i := by
      have := row i (sr is')
      have := cap i (sr is')
      change entries T R i ≤ R.length-16
      omega
    have res := sat S le
    rw [sum_flat] at res
    exact res
  have count := internal_count m.1 nr
  have costA := block_a m.1 b nr na ma mc
  have costC := (flat C cr).1
  have lens : C.length = 11 ∧ R.length = 33 := by
    rcases cases with ⟨lc,lr⟩|ok
    · have costB := (flat B br).1
      rw [la,lc] at costA
      rw [lc,lr] at costC
      rw [lb,lr] at costB
      rw [lr] at count
      omega
    exact ok
  obtain ⟨lc,lr⟩ := lens
  have bh := all_mem nh nb hb (by omega)
  obtain ⟨costB,satB⟩ := score_b nr nb nf fb mb mc (fun i ib => hit i (bh ib))
    strict row cap eq lc lr lb lf
  rw [lr] at count
  rw [la,lc] at costA
  rw [lc,lr] at costC
  have sameB := satB (by omega)
  have sameC := (flat C cr).2 (by rw [lr,lc]; omega)
  have allC (i) (ic : i ∈ C) : indeg T i = 18 ∧ entries T R i + 1 = indeg T i := by
    have := row i (cr ic)
    have := cap i (cr ic)
    have := sameC i ic
    omega
  have into (i) (ia : i ∈ A) : entries T R i ≤ entries T A i + 11 := by
    rw [← lc]
    unfold entries
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset (nr.filter _)
    intro j hj
    obtain ⟨jr,ji⟩ := List.mem_filter.mp hj
    apply List.mem_append.mpr
    by_cases jx : j ∈ X
    · exact .inl (List.mem_filter.mpr ⟨xa jx,ji⟩)
    exact .inr ((mc j).mpr ⟨jr,jx,fun jy =>
      m.1.2 i j (b.cross i ((ma i).mp ia).2 j jy) (of_decide_eq_true ji)⟩)
  have full := (sat A (g := fun i => entries T A i + 11) into).2 (by
    rw [sum_cap,la]
    have := internal_count m.1 na
    rw [la] at this
    omega)
  refine ⟨lc,xr,?_,?_⟩
  · intro z zc
    refine ⟨(allC z zc).1,?_⟩
    intro i ix
    apply Classical.byContradiction
    intro no
    let P := R.filter fun j => decide (T j i)
    let Q := A.filter fun j => decide (T j i)
    have nd : (z :: P).Nodup := List.nodup_cons.mpr ⟨by simp [P,no],nr.filter _⟩
    have sub : z :: P ⊆ Q ++ C := by
      intro j hj
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hj with rfl|p
      · exact .inr zc
      obtain ⟨jr,ji⟩ := List.mem_filter.mp p
      by_cases jx : j ∈ X
      · exact .inl (List.mem_filter.mpr ⟨xa jx,ji⟩)
      exact .inr ((mc j).mpr ⟨jr,jx,fun jy => m.1.2 i j (b.cross i ix j jy) (of_decide_eq_true ji)⟩)
    have cnt := nd.length_le_of_subset sub
    rw [List.length_cons,List.length_append] at cnt
    have same : P.length = Q.length + 11 := full i (xa ix)
    omega
  intro i ir good j jr ij
  have same : entries T R i + 1 = indeg T i := by
    rcases good with ic|⟨ib,many⟩
    · exact (allC i ic).2
    exact sameB i ib many
  apply Classical.byContradiction
  intro no
  have force : Forced D i j := ⟨m.2.1 i j ij,no⟩
  have gain : entries (rev (Forced D)) [j] i = 1 := by simp [entries,rev,force]
  have sub : [j] ⊆ R := by simpa
  have := (retained_row (k := 17) (by decide) d h m.1 nr (by simp) sub closed i ir).1
  omega

end Spanning.Seventeen
