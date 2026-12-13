module

public import Alspach.L2HLow
public import Alspach.L2HExceptional
public import Alspach.Lemma7
public import Alspach.KS5
public import Alspach.KS34Main
public import Alspach.SC1

@[expose] public section

namespace Alspach.L2H

open Finset KS34

private def connections (d : ℕ) : Finset ℕ :=
  match d with
  | 4 => {1,2,3,4}
  | 5 => {1,2,3,4,6}
  | 6 => {1,2,3,4,5,7}
  | 7 => {1,2,3,4,5,6,7}
  | _ => {1,2,3,4,5,6,7,8}

private def largest (d : ℕ) : ℕ :=
  match d with
  | 4 => 4
  | 5 => 6
  | 6 => 7
  | _ => d

private theorem row {d : ℕ} (hd : 4 ≤ d) (h8 : d ≤ 8) :
    (connections d, d, largest d) ∈ JFW.Lemma7.sets ∧
    (connections d).card = d ∧
    (d ≤ 7 → connections d ∈ sets11) ∧
    (connections d = {1,2,3,4,6} → d = 5) ∧
    (connections d = {1,2,3,4,5,6,7} → d = 7) ∧
    (connections d = {1,2,3,4} ∨ connections d = {1,2,3,4,6} ∨
      connections d = {1,2,3,4,5,7} ∨ connections d = {1,2,3,4,5,6,7} ∨
      connections d = {1,2,3,4,5,6,7,8}) := by
  interval_cases d <;> decide

private theorem good_row {n d : ℕ} (hn : 15 ≤ n) (hd : 4 ≤ d) (h8 : d ≤ 8)
    (hdeg : d ≤ (n-1)/2) :
    Good n (connections d) ∧ 2*(largest d)+1 ≤ n ∧ ∀ x ∈ connections d, 2*x+1 ≤ n := by
  have hm : 2*(largest d)+1 ≤ n := by interval_cases d <;> simp [largest] <;> omega
  have h := JFW.Lemma7.sets_card_max _ (row hd h8).1
  have hmin : ∀ x ∈ connections d, 1 ≤ x := by
    interval_cases d <;> intro x hx <;> simp [connections] at hx <;> omega
  exact ⟨fun x hx => ⟨hmin x hx, by have hb : x ≤ largest d := h.2.2 x hx; omega⟩, hm,
    fun x hx => by have hb : x ≤ largest d := h.2.2 x hx; omega⟩

private theorem plain_row {n d : ℕ} [NeZero n] {S : List ℕ} (hn : 15 ≤ n)
    (hd : 4 ≤ d) (h8 : d ≤ 8) (hdeg : d ≤ (n-1)/2)
    (hr : ∀ x ∈ S, 3 ≤ x ∧ x < n) (hc : LongCount S ≤ 1)
    (hs : S.sum = d*n) (hex : connections d = {1,2,3,4,6} → ¬ JFW.Lemma7.Exception n S) :
    Plain n (connections d) S := by
  have hpos := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < n)
  obtain ⟨k,R,hp,hR⟩ := distinguished_length (by omega : 0 < S.sum) (fun x hx => (hr x hx).1) hc
  have hk := hr k (hp.mem_iff.2 List.mem_cons_self)
  have he := hp.sum_eq
  rw [List.sum_cons] at he
  obtain ⟨cs,hcs,hl⟩ := JFW.Lemma7.lemma7 (row hd h8).1
    (good_row hn hd h8 hdeg).2.1 hk.1 hk.2.le hR (by omega) (by
      intro hD hX
      apply hex hD
      unfold JFW.Lemma7.Exception at hX ⊢
      rwa [hp.count_eq 3, hp.count_eq 5, hp.length_eq])
  exact ⟨cs,hcs,hl.trans hp.symm⟩

/-- V Lemma 4, Case 3. -/
theorem manyFives {n d r h : ℕ} [NeZero n] {M S : List ℕ} (hn : 15 ≤ n)
    (hd : 4 ≤ d) (h8 : d ≤ 8) (hh : 2 ≤ h) (hm : IsAncestor n M)
    (hp : M.Perm (S ++ (List.replicate (r*n) 5 ++ List.replicate h n)))
    (hs : S.sum = d*n) (hN : nu n S = 0) (h5 : 3 ≤ nu 5 M) : MDecomp (Fin n) M := by
  have hr := nonham_range (split_range hm hp) hN
  have hc := oneLong (fun x hx => (hr x hx).2) (mid_left hm hp)
  have ht := split_quota (by omega : 0 < n) hp hs (w := 5*r+h)
    (by simp; ring) hm.1
  obtain ⟨_,card,_,hd5,_,hsets⟩ := row hd h8
  have hD := good_row hn hd h8 (by omega)
  have hb := hm.2.2.2.1 (by omega : 2 ≤ nu 5 M)
  have hsub := hp.count_eq 3
  simp only [List.count_append] at hsub
  change 3 * M.count 3 + 10 ≤ n at hb
  have noex : connections d = {1,2,3,4,6} → ¬ JFW.Lemma7.Exception n S := by
    intro eq exc
    have d5 := hd5 eq
    rw [d5] at hs
    rcases exc with ⟨_,hc3⟩ | ⟨_,hc5,hc3⟩
    · have eqL := all_triangles hc3
      have he := congrArg List.sum eqL
      rw [List.sum_replicate_nat] at he
      omega
    · have he := (triangles_one_five hc5 hc3).sum_eq
      rw [List.sum_append, List.sum_replicate_nat] at he
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at he
      omega
  have plain := plain_row hn hd h8 (by omega) hr hc hs noex
  obtain ⟨F,cs,hF,ho,hev,hcs,hl⟩ := KS5.lemma12 (n := n) (r := r) hsets hh (by rw [card]; omega)
  exact glue hD.1 hp plain ⟨F,cs,hF,ho,hev,hcs,List.Perm.of_eq hl⟩

/-- V Lemma 4, Case 4, including both families of possible exceptions. -/
theorem fewFives {n d t q h : ℕ} [NeZero n] {M S : List ℕ} (hn : 15 ≤ n)
    (hd : 4 ≤ d) (h7 : d ≤ 7) (hh : 2 ≤ h) (hm : IsAncestor n M)
    (hp : M.Perm (S ++ shape n t q h)) (hs : S.sum = d*n) (hN : nu n S = 0)
    (h5 : nu 5 M ≤ 2)
    (htri : ¬ ∃ a : ℕ, 3*a = 5*n ∧ S.Perm (List.replicate a 3)) : MDecomp (Fin n) M := by
  have hr := nonham_range (split_range hm hp) hN
  have hc := oneLong (fun x hx => (hr x hx).2) (mid_left hm hp)
  have ht := split_quota (by omega : 0 < n) hp hs (w := 3*t+4*q+h)
    (by simp [shape]; ring) hm.1
  obtain ⟨_,card,sets,hd5,hd7,_⟩ := row hd (by omega : d ≤ 8)
  have hD := good_row hn hd (by omega : d ≤ 8) (by omega)
  have H5 : S.count 5 ≤ 2 := by
    have e := hp.count_eq 5
    rw [List.count_append] at e
    change M.count 5 ≤ 2 at h5
    omega
  by_cases hex : Exception11 (connections d) n t h
  · obtain ⟨rfl,eq7,htn⟩ := hex
    have e7 := hd7 eq7
    subst d
    rcases htn with ⟨hnn,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hnn with rfl | rfl
      · have q0 : q = 0 := by omega
        subst q
        exact (mdecomp_of_dec (exceptional25 hr hc H5 hs)).of_perm
          (by simpa [shape, List.append_assoc] using hp.symm)
      · have q0 : q = 0 := by omega
        subst q
        exact (mdecomp_of_dec (exceptional26 hr hc H5 hs)).of_perm
          (by simpa [shape, List.append_assoc] using hp.symm)
    · have q0 : q = 0 := by omega
      subst q
      exact (mdecomp_of_dec (exceptional31 hr hc H5 hs)).of_perm
        (by simpa [shape, List.append_assoc] using hp.symm)
  by_cases hexc : connections d = {1,2,3,4,6} ∧ JFW.Lemma7.Exception n S
  · obtain ⟨eq5,hx⟩ := hexc
    have d5 := hd5 eq5
    subst d
    rcases hx with ⟨_,hc3⟩ | ⟨hn6,hc5,hc3⟩
    · have eqL := all_triangles hc3
      have he := congrArg List.sum eqL
      rw [List.sum_replicate_nat] at he
      exact (htri ⟨_, by omega, List.Perm.of_eq eqL⟩).elim
    · have p5 := triangles_one_five hc5 hc3
      have he := p5.sum_eq
      rw [List.sum_append, List.sum_replicate_nat] at he
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at he
      have e3 : (5*n-5)/3 = S.count 3 := by omega
      obtain ⟨F,cs,hcs,hl⟩ := SC1.sc1 KS34.lemma11 hn6 (by omega) hh (by omega : 3*t+4*q+h=(n-1)/2-5)
      have hM := MDecomp.of_even (V := ZMod n) (M := cs.map List.length)
        (by rw [ZMod.card]; exact Nat.even_iff.2 (by omega)) hcs.1.oneFactor
        (isDecomp_iff_leave_eq_empty.2 ⟨hcs.1.packing,hcs.2⟩) rfl
      rw [e3, List.append_assoc] at hl
      have pM := hp.trans ((p5.append_right _).trans List.perm_append_comm)
      exact ((hM.of_perm (hl.trans pM.symm)).congr (Fintype.equivFinOfCardEq (ZMod.card n)))
  exact glue hD.1 hp (plain_row hn hd (by omega) (by omega) hr hc hs
    (fun eq hx => hexc ⟨eq,hx⟩))
    (KS34.lemma11 n (connections d) t q h (sets h7) hD.2.2 hh (by rw [card]; omega) hex)

end Alspach.L2H
