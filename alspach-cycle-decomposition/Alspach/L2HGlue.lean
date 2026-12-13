module

public import Alspach.SCDec
public import Alspach.IndHyp

@[expose] public section

namespace Alspach.L2H

open Finset KS34

variable {n : ℕ} [NeZero n]

/-- Turn the circulant presentation of the full graph into the target on Fin n. -/
theorem mdecomp_of_dec {L : List ℕ} (hd : Dec n (Icc 1 (n/2)) L) :
    MDecomp (Fin n) L := by
  obtain ⟨F, cs, -, ho, he, hc, hp⟩ := hd
  rw [← completeEdges_eq_circulant] at hc
  have card := ZMod.card n
  have h : MDecomp (ZMod n) (cs.map List.length) := by
    refine ⟨F, cs, fun h => ho ?_, fun h => he ?_, hc, rfl⟩
    · rw [card] at h; exact Nat.odd_iff.1 h
    · rw [card] at h; exact Nat.even_iff.1 h
  exact (h.of_perm hp).congr (Fintype.equivFinOfCardEq card)

/-- Join the plain circulant on the chosen differences to its complement. -/
theorem glue {D : Finset ℕ} {L R M : List ℕ} (hD : Good n D) (hp : M.Perm (L ++ R))
    (hL : Plain n D L) (hR : Dec n (comp n D) R) : MDecomp (Fin n) M := by
  have hsub : D ⊆ Icc 1 (n/2) := by
    intro x hx
    obtain ⟨a,b⟩ := hD x hx
    exact mem_Icc.2 ⟨a, by omega⟩
  have h := Dec.union_plain hL hR Finset.sdiff_disjoint.symm hD (good_comp D)
  have hU : D ∪ comp n D = Icc 1 (n/2) := by
    rw [Finset.union_comm, comp, Finset.sdiff_union_of_subset hsub]
  exact mdecomp_of_dec ((h.congr hU).perm hp.symm)

/-- In Cases 1 and 2 the complement is an interval of differences and all its
cycles are Hamilton cycles. -/
theorem ham_tail {d h : ℕ} (hh : 1 ≤ h) (he : d + h = (n-1)/2) :
    Dec n (comp n (Icc 1 d)) (List.replicate h n) := by
  obtain ⟨F, cs, hF, ho, hev, hd, hl⟩ := H4.hamPM_bm (n := n) hh (by omega)
  have hEq : comp n (Icc 1 d) = Icc ((n-1)/2 + 1 - h) (n/2) := by
    ext x
    simp only [comp, mem_sdiff, mem_Icc]
    omega
  rw [hEq]
  exact ⟨F,cs,hF,ho,hev,hd,List.Perm.of_eq hl⟩

omit [NeZero n] in
theorem split_quota {d w : ℕ} {M S R : List ℕ} (hn : 0 < n)
    (hp : M.Perm (S ++ R)) (hs : S.sum = d*n) (hr : R.sum = w*n)
    (hm : IsAdmissible n M) : d+w = (n-1)/2 := by
  have e := hp.sum_eq
  rw [hm.2, List.sum_append, hr, hs, ← Nat.add_mul, Nat.mul_comm n] at e
  exact Nat.eq_of_mul_eq_mul_right hn e.symm

omit [NeZero n] in
/-- The total size gives the number of Hamilton cycles in the complement. -/
theorem quota {d h : ℕ} {M S : List ℕ} (hn : 0 < n)
    (hp : M.Perm (S ++ List.replicate h n)) (hs : S.sum = d*n)
    (hm : IsAdmissible n M) : d+h = (n-1)/2 := by
  have e := hp.sum_eq
  rw [hm.2, List.sum_append, List.sum_replicate_nat, hs, ← Nat.add_mul, Nat.mul_comm n] at e
  exact Nat.eq_of_mul_eq_mul_right hn e.symm

end Alspach.L2H
