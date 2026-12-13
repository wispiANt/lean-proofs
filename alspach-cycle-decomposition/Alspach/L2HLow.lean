module

public import Alspach.L2HGlue
public import Alspach.L2HLists
public import Alspach.MS
public import Alspach.S12
public import Alspach.S123HL86

@[expose] public section

namespace Alspach.L2H

open Finset KS34

private theorem longCount_eq_mid {n : ℕ} {L : List ℕ} (hr : ∀ x ∈ L, x < n) :
    LongCount L = nuMid n L := by
  apply List.countP_congr
  intro x hx
  have := hr x hx
  simp; omega

theorem mid_left {n : ℕ} {M L R : List ℕ} (hm : IsAncestor n M) (hp : M.Perm (L ++ R)) :
    nuMid n L ≤ 1 := by
  have h := hm.2.1
  unfold nuMid at h ⊢
  rw [List.Perm.countP_eq _ hp, List.countP_append] at h
  omega

theorem split_range {n : ℕ} {M L R : List ℕ} (hm : IsAncestor n M) (hp : M.Perm (L ++ R)) :
    ∀ x ∈ L, 3 ≤ x ∧ x ≤ n :=
  fun x hx => hm.1.1 x (hp.mem_iff.2 (List.mem_append_left R hx))

theorem nonham_range {n : ℕ} {L : List ℕ} (hr : ∀ x ∈ L, 3 ≤ x ∧ x ≤ n)
    (hn : nu n L = 0) : ∀ x ∈ L, 3 ≤ x ∧ x < n := by
  intro x hx
  have hh := hr x hx
  have hne : x ≠ n := fun h => List.count_eq_zero.1 hn (h ▸ hx)
  omega

theorem oneLong {n : ℕ} {L : List ℕ} (hr : ∀ x ∈ L, x < n) (hmid : nuMid n L ≤ 1) :
    LongCount L ≤ 1 := by rwa [longCount_eq_mid hr]

/-- Case 1 of V Lemma 4. -/
theorem caseTwo {n : ℕ} [NeZero n] (hn : 15 ≤ n) {M S : List ℕ} (h : ℕ)
    (hm : IsAncestor n M) (hh : 1 ≤ h) (hp : M.Perm (S ++ List.replicate h n))
    (hs : S.sum = 2*n) (hc : nu n S = 1) : MDecomp (Fin n) M := by
  have hr := split_range hm hp
  have hmem : n ∈ S := List.count_pos_iff.1 (by change 0 < nu n S; omega)
  have p := (List.perm_cons_erase hmem).trans (List.perm_append_singleton _ _).symm
  obtain ⟨cs, hcs, hlen⟩ := circulant_one_two_decomp (n := n) (by omega) (S.erase n)
    (fun x hx => hr x (p.mem_iff.2 (List.mem_append_left _ hx))) (p.sum_eq.symm.trans hs)
  have hI : ({1,2} : Finset ℕ) = Icc 1 2 := by decide
  have hd : Plain n (Icc 1 2) S := by
    rw [← hI]
    exact ⟨cs,hcs,(List.Perm.of_eq hlen).trans p.symm⟩
  exact glue (fun x hx => by have := mem_Icc.1 hx; omega) hp hd
    (ham_tail hh (quota (by omega) hp hs hm.1))

/-- Case 2. Use Lemma 9 when S contains a Hamilton cycle and Lemma 7 otherwise. -/
theorem caseThree {n : ℕ} [NeZero n] (hn : 15 ≤ n) {M S : List ℕ} (h : ℕ)
    (hm : IsAncestor n M) (hh : 1 ≤ h) (hp : M.Perm (S ++ List.replicate h n))
    (hs : S.sum = 3*n) (hc : nu n S ≤ 1) : MDecomp (Fin n) M := by
  have hr := split_range hm hp
  have hmid := mid_left hm hp
  have hd : Plain n {1,2,3} S := by
    by_cases hmN : n ∈ S
    · have p := List.perm_cons_erase hmN
      have hcnt := p.count_eq n
      change S.count n ≤ 1 at hc
      simp only [List.count_cons_self] at hcnt
      have hRzero : nu n (S.erase n) = 0 := by unfold nu; omega
      have hrR := nonham_range (fun x (hx : x ∈ S.erase n) =>
        hr x (p.mem_iff.2 (List.mem_cons_of_mem _ hx))) hRzero
      have hRmid : nuMid n (S.erase n) ≤ 1 := by
        unfold nuMid at hmid ⊢
        rw [List.Perm.countP_eq _ p, List.countP_cons] at hmid
        split_ifs at hmid <;> omega
      have es := p.sum_eq
      rw [List.sum_cons] at es
      obtain ⟨k, R, pR, hsmall⟩ := distinguished_length (by omega : 0 < (S.erase n).sum)
        (fun x hx => (hrR x hx).1) (oneLong (fun x hx => (hrR x hx).2) hRmid)
      have hk := hrR k (pR.mem_iff.2 List.mem_cons_self)
      have er := pR.sum_eq
      rw [List.sum_cons] at er
      obtain ⟨cs,hd,hp'⟩ := JFW.S123H.lemma9 (n := n) (by omega) hk.1 hk.2.le hsmall (by omega)
      exact ⟨cs,hd,hp'.trans (p.trans (pR.cons n)).symm⟩
    · have hr' := nonham_range hr (List.count_eq_zero.2 hmN)
      obtain ⟨k,R,p,hsmall⟩ := distinguished_length (by omega : 0 < S.sum)
        (fun x hx => (hr x hx).1) (oneLong (fun x hx => (hr' x hx).2) hmid)
      have hk := hr k (p.mem_iff.2 List.mem_cons_self)
      have es := p.sum_eq
      rw [List.sum_cons] at es
      obtain ⟨cs,hd,hp'⟩ := JFW.Sof3.lemma51 (n := n) (by omega) hk.1 hk.2 hsmall (by omega)
      exact ⟨cs,hd,hp'.trans p.symm⟩
  have hI : ({1,2,3} : Finset ℕ) = Icc 1 3 := by decide
  rw [hI] at hd
  exact glue (fun x hx => by have := mem_Icc.1 hx; omega) hp hd
    (ham_tail hh (quota (by omega) hp hs hm.1))

end Alspach.L2H
