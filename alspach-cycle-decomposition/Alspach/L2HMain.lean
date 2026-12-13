module

public import Alspach.L2HLarge

@[expose] public section

namespace Alspach.L2H

/-- The triangle/Hamilton result of Bryant and Maenhaut, in its source's packing interface. -/
def TriangleHamilton : Prop :=
  ∀ {n a h : ℕ} [NeZero n], 2 ≤ h → 3*a+h*n = n*((n-1)/2) →
    ∃ ts hs : List (List (ZMod n)), ts.length = a ∧ (∀ c ∈ ts, c.length = 3) ∧ hs.length = h ∧
      (∀ c ∈ hs, c.length = n) ∧ IsPacking (completeEdges (ZMod n)) (ts ++ hs) ∧
      (n % 2 = 1 → IsDecomp (completeEdges (ZMod n)) (ts ++ hs)) ∧
      (n % 2 = 0 → ∀ v, Alspach.deg (leave (completeEdges (ZMod n)) (ts ++ hs)) v = 1)

private theorem lengths {n k : ℕ} {cs : List (List (ZMod n))}
    (h : ∀ c ∈ cs, c.length = k) : cs.map List.length = List.replicate cs.length k := by
  refine List.eq_replicate_iff.2 ⟨by simp, ?_⟩
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hb
  exact h c hc

private theorem leave_factor {n : ℕ} [NeZero n] {cs : List (List (ZMod n))}
    (hd : ∀ v, Alspach.deg (leave (completeEdges (ZMod n)) cs) v = 1) :
    IsOneFactor (leave (completeEdges (ZMod n)) cs) := by
  refine ⟨fun e he => mem_completeEdges.1 (leave_subset he), fun v => ?_⟩
  obtain ⟨e,he⟩ := Finset.card_eq_one.1 (hd v)
  have hmem : e ∈ (leave (completeEdges (ZMod n)) cs).filter (fun e => v ∈ e) := by
    rw [he]; exact Finset.mem_singleton_self e
  refine ⟨e,Finset.mem_filter.1 hmem,fun e' he' => ?_⟩
  have h' : e' ∈ (leave (completeEdges (ZMod n)) cs).filter (fun e => v ∈ e) := Finset.mem_filter.2 he'
  rw [he] at h'
  exact Finset.mem_singleton.1 h'

theorem triangles_hamilton (HBM : TriangleHamilton) {n : ℕ} [NeZero n] (hn : 15 ≤ n)
    {M : List ℕ} (hm : IsAncestor n M) (hh : 2 ≤ nu n M)
    (hall : ∀ x ∈ M, x = 3 ∨ x = n) : MDecomp (Fin n) M := by
  have hp := two_length_perm (by omega : 3 < n) hall
  have es := hp.sum_eq
  rw [hm.1.2, List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat] at es
  obtain ⟨ts,cs,ht,ht3,hc,hcn,hP,ho,he⟩ := HBM (n := n) hh (a := M.count 3) (by unfold nu; omega)
  have hl : ((ts ++ cs).map List.length).Perm M := by
    rw [List.map_append, lengths ht3, lengths hcn, ht, hc]
    exact hp.symm
  have card := ZMod.card n
  have H : MDecomp (ZMod n) ((ts ++ cs).map List.length) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact MDecomp.of_even (by rw [card]; exact Nat.even_iff.2 h0) (leave_factor (he h0))
        (H4.decomp_sdiff_leave hP) rfl
    · exact MDecomp.of_odd (by rw [card]; exact Nat.odd_iff.2 h1) (ho h1) rfl
  exact (H.of_perm hl).congr (Fintype.equivFinOfCardEq card)

/-- V Lemma 4 for n ≥ 15, with the external Bryant–Maenhaut theorem explicit. -/
theorem manyHams_of_bm (HBM : TriangleHamilton) {n : ℕ} (hn : 15 ≤ n)
    {M : List ℕ} (hm : IsAncestor n M) (hh : 2 ≤ nu n M) : MDecomp (Fin n) M := by
  let : NeZero n := ⟨by omega⟩
  by_cases hall : ∀ x ∈ M, x = 3 ∨ x = n
  · exact triangles_hamilton HBM hn hm hh hall
  push Not at hall
  obtain ⟨S,T,hp,⟨d,d2,d8,hs,d7⟩,h2,h3,hi,lo,ex⟩ := msLemma hm hh hall
  by_cases e2 : d = 2
  · subst d
    obtain ⟨hN,h,hh,rfl⟩ := h2 hs
    exact caseTwo hn h hm hh hp hs hN
  by_cases e3 : d = 3
  · subst d
    obtain ⟨hN,h,hh,rfl⟩ := h3 hs
    exact caseThree hn h hm hh hp hs hN
  by_cases many : 3 ≤ nu 5 M
  · obtain ⟨hN,r,h,hh,rfl⟩ := hi ⟨d,by omega,d8,hs⟩ many
    exact manyFives hn (by omega) d8 hh hm hp hs hN many
  · have few : nu 5 M ≤ 2 := by omega
    obtain ⟨hN,t,q,h,hh,rfl⟩ := lo ⟨d,by omega,d7 few,hs⟩ few
    exact fewFives hn (by omega) (d7 few) hh hm hp hs hN few ex

end Alspach.L2H
