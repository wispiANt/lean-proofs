module

public import Alspach.L2HLists
public import Alspach.SC2
public import Alspach.Lists

@[expose] public section

namespace Alspach.L2H

open Finset KS34

/-- Both parts of a split inherit the bound on non-small entries, including
the part that contains the possible exceptional length. -/
private theorem pieces {n : ℕ} [NeZero n] (hn : n = 25 ∨ n = 26 ∨ n = 31)
    {L : List ℕ} (hr : ∀ x ∈ L, 3 ≤ x ∧ x < n) (hone : LongCount L ≤ 1)
    (h5 : L.count 5 ≤ 2) (hs : L.sum = 7*n) :
    SC2.Parts n L := by
  obtain ⟨A, B, hp, hA, hB⟩ := exception_partition hn hr hone h5 hs
  have h9 : 9 ≤ n := by omega
  have hab : LongCount A + LongCount B ≤ 1 := by
    unfold LongCount at hone ⊢
    rwa [List.Perm.countP_eq _ hp, List.countP_append] at hone
  have ra : ∀ x ∈ A, 3 ≤ x ∧ x < n := fun x hx => hr x (hp.mem_iff.2 (List.mem_append_left B hx))
  have rb : ∀ x ∈ B, 3 ≤ x ∧ x < n := fun x hx => hr x (hp.mem_iff.2 (List.mem_append_right A hx))
  obtain ⟨ka, A', pa, sa⟩ := distinguished_length (by omega : 0 < A.sum)
    (fun x hx => (ra x hx).1) (by omega)
  obtain ⟨kb, B', pb, sb⟩ := distinguished_length (by omega : 0 < B.sum)
    (fun x hx => (rb x hx).1) (by omega)
  have hka := ra ka (pa.mem_iff.2 List.mem_cons_self)
  have hkb := rb kb (pb.mem_iff.2 List.mem_cons_self)
  have eqA := pa.sum_eq
  have eqB := pb.sum_eq
  simp only [List.sum_cons] at eqA eqB
  have da : Plain n {1,2,3} (ka :: A') :=
    JFW.Sof3.lemma51 (by omega) hka.1 hka.2.le sa (by omega)
  have db : Plain n {1,2,3,4} (kb :: B') :=
    JFW.Sof4.lemma57 h9 hkb.1 hkb.2.le sb (by omega)
  exact ⟨A, B, da.perm pa.symm, db.perm pb.symm, hp⟩

/-- The exceptional graphs have fixed difference sets. Their gluing works for
any pair of lists accepted by Lemma 7, including one middle-length cycle. -/
theorem exceptional25 {Ms : List ℕ} (hr : ∀ x ∈ Ms, 3 ≤ x ∧ x < 25)
    (hone : LongCount Ms ≤ 1) (h5 : Ms.count 5 ≤ 2) (hsum : Ms.sum = 7 * 25) :
    Dec 25 (Icc 1 (25 / 2)) (Ms ++ List.replicate 25 3 ++ [25, 25]) :=
  SC2.dec25_of_parts (pieces (n := 25) (by decide) hr hone h5 hsum)

theorem exceptional26 {Ms : List ℕ} (hr : ∀ x ∈ Ms, 3 ≤ x ∧ x < 26)
    (hone : LongCount Ms ≤ 1) (h5 : Ms.count 5 ≤ 2) (hsum : Ms.sum = 7 * 26) :
    Dec 26 (Icc 1 (26 / 2)) (Ms ++ List.replicate 26 3 ++ [26, 26]) :=
  SC2.dec26_of_parts (pieces (n := 26) (by decide) hr hone h5 hsum)

theorem exceptional31 {Ms : List ℕ} (hr : ∀ x ∈ Ms, 3 ≤ x ∧ x < 31)
    (hone : LongCount Ms ≤ 1) (h5 : Ms.count 5 ≤ 2) (hsum : Ms.sum = 7 * 31) :
    Dec 31 (Icc 1 (31 / 2)) (Ms ++ List.replicate 62 3 ++ [31, 31]) :=
  SC2.dec31_of_parts (pieces (n := 31) (by decide) hr hone h5 hsum)

/-- At this actual 25-ancestor split the small part has only 24 triangles and a 7. -/
private def witnessPart : List ℕ := List.replicate 24 3 ++ List.replicate 24 4 ++ [7]

example : IsAncestor 25 (witnessPart ++ List.replicate 25 3 ++ [25,25]) ∧
    witnessPart.sum = 7*25 ∧ witnessPart.count 3 < 25 ∧ 7 ∈ witnessPart := by decide +kernel

end Alspach.L2H
