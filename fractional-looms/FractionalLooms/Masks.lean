module
public import FractionalLooms.Tiles

@[expose] public section
namespace Loom
open Finset

-- A bit records whether every tile for a pair of points is touched.
private def coins (d : Bool) (w : ℕ) := if d then w else 0

private def exposed0 (_d0 d1 d2 d3 _d4 _d5 d6 d7 _d8 d9 : Bool) : Bool := (!d1 && !d3) || (!d2 && !d9) || (!d6 && !d7)
private def exposed1 (_d0 _d1 d2 d3 d4 d5 _d6 d7 d8 _d9 : Bool) : Bool := (!d2 && !d4) || (!d3 && !d5) || (!d7 && !d8)
private def exposed2 (d0 _d1 _d2 d3 d4 _d5 d6 _d7 d8 d9 : Bool) : Bool := (!d0 && !d3) || (!d4 && !d6) || (!d8 && !d9)
private def exposed3 (d0 d1 _d2 _d3 d4 d5 _d6 d7 _d8 d9 : Bool) : Bool := (!d0 && !d7) || (!d1 && !d4) || (!d5 && !d9)
private def exposed4 (d0 d1 d2 _d3 _d4 d5 d6 _d7 d8 _d9 : Bool) : Bool := (!d0 && !d2) || (!d1 && !d8) || (!d5 && !d6)
private def linkCost (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Bool) := coins d0 2 + coins d1 2 + coins d2 2 + coins d3 2 + coins d4 2 + coins d5 1 + coins d6 1 + coins d7 1 + coins d8 1 + coins d9 1
private def extraCost (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Bool) := coins (exposed0 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9) 2 + coins (exposed1 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9) 2 + coins (exposed2 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9) 2 + coins (exposed3 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9) 2 + coins (exposed4 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9) 2
-- The 1024 simple graphs give three possible lower bounds.
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 2000000 in
private theorem masks : ∀ (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Bool),
    9 ≤ linkCost d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 ∨
    10 ≤ linkCost d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 + extraCost d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 ∨
    (exposed0 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true ∧ d0 = true ∧ d4 = true ∧ d5 = true ∧ d8 = true) ∨
    (exposed1 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true ∧ d0 = true ∧ d1 = true ∧ d6 = true ∧ d9 = true) ∨
    (exposed2 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true ∧ d1 = true ∧ d2 = true ∧ d5 = true ∧ d7 = true) ∨
    (exposed3 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true ∧ d2 = true ∧ d3 = true ∧ d6 = true ∧ d8 = true) ∨
    (exposed4 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true ∧ d3 = true ∧ d4 = true ∧ d7 = true ∧ d9 = true) := by decide +kernel

private def paid (u v : Finset T) := decide (v ⊆ u)
private theorem cost_le {u v : Finset T} {b : Bool} {n : ℕ}
    (hn : v.card = n) (h : b = true → v ⊆ u) :
    coins b n ≤ (v ∩ u).card := by
  unfold coins
  split
  · rw [inter_eq_left.mpr (h ‹_›),hn]
  · exact Nat.zero_le _

private theorem forcePrivate {s : Finset Cell} (h : Hits A s)
    {v w z : Finset T}
    (he : ∀ i ∈ v, ∀ j ∈ w, ∀ k ∈ z,
      (∀ p : P, ∃ l ∈ ({i,j,k} : Finset T), p ∈ pts l) ∧
      (∑ l ∈ ({i,j,k} : Finset T), size l) = 8)
    (ha : paid (s.image Sigma.fst) v = false)
    (hb : paid (s.image Sigma.fst) w = false) :
    z ⊆ s.image Sigma.fst := by
  simp [paid] at ha hb
  obtain ⟨i,hi,gi⟩ := not_subset.mp ha
  obtain ⟨j,hj,gj⟩ := not_subset.mp hb
  intro k hk
  obtain ⟨hs,hc⟩ := he i hi j hj k hk
  obtain ⟨x,hx,hxs⟩ := h _ ⟨{i,j,k},hs,hc,rfl⟩
  have hm := mem_image_of_mem Sigma.fst hxs
  simp only [mem_fill,mem_insert,mem_singleton] at hx
  rcases hx with e|e|e <;> rw [e] at hm
  · contradiction
  · contradiction
  · exact hm

private theorem add_cost {u v w : Finset T} {a b : ℕ}
    (h : Disjoint v w) (ha : a ≤ (v ∩ u).card) (hb : b ≤ (w ∩ u).card) :
    a + b ≤ ((v ∪ w) ∩ u).card := by
  rw [union_inter_distrib_right,card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
  exact Nat.add_le_add ha hb

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem touch_cases (s : Finset Cell) (h : Hits A s) :
    9 ≤ ((s.image Sigma.fst).filter fun i => i.val < 15).card ∨
    10 ≤ (s.image Sigma.fst).card ∨ ∃ p, star p ⊆ s.image Sigma.fst := by
  let u := s.image Sigma.fst
  let d0 := paid u {0, 5}
  let d1 := paid u {1, 6}
  let d2 := paid u {2, 7}
  let d3 := paid u {3, 8}
  let d4 := paid u {4, 9}
  let d5 := paid u {10}
  let d6 := paid u {11}
  let d7 := paid u {12}
  let d8 := paid u {13}
  let d9 := paid u {14}
  have e0 : exposed0 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true → ({15, 20} : Finset T) ⊆ u := by
    simp only [exposed0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
    · exact forcePrivate h (v := {1, 6}) (w := {3, 8}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {2, 7}) (w := {14}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {11}) (w := {12}) (by decide +kernel) ha hb
  have e1 : exposed1 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true → ({16, 21} : Finset T) ⊆ u := by
    simp only [exposed1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
    · exact forcePrivate h (v := {2, 7}) (w := {4, 9}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {3, 8}) (w := {10}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {12}) (w := {13}) (by decide +kernel) ha hb
  have e2 : exposed2 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true → ({17, 22} : Finset T) ⊆ u := by
    simp only [exposed2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
    · exact forcePrivate h (v := {0, 5}) (w := {3, 8}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {4, 9}) (w := {11}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {13}) (w := {14}) (by decide +kernel) ha hb
  have e3 : exposed3 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true → ({18, 23} : Finset T) ⊆ u := by
    simp only [exposed3, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
    · exact forcePrivate h (v := {0, 5}) (w := {12}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {1, 6}) (w := {4, 9}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {10}) (w := {14}) (by decide +kernel) ha hb
  have e4 : exposed4 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 = true → ({19, 24} : Finset T) ⊆ u := by
    simp only [exposed4, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
    · exact forcePrivate h (v := {0, 5}) (w := {2, 7}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {1, 6}) (w := {13}) (by decide +kernel) ha hb
    · exact forcePrivate h (v := {10}) (w := {11}) (by decide +kernel) ha hb
  have c0 := cost_le (u := u) (v := {0, 5}) (n := 2) (by decide) (b := d0) (fun h => of_decide_eq_true h)
  have c1 := cost_le (u := u) (v := {1, 6}) (n := 2) (by decide) (b := d1) (fun h => of_decide_eq_true h)
  have c2 := cost_le (u := u) (v := {2, 7}) (n := 2) (by decide) (b := d2) (fun h => of_decide_eq_true h)
  have c3 := cost_le (u := u) (v := {3, 8}) (n := 2) (by decide) (b := d3) (fun h => of_decide_eq_true h)
  have c4 := cost_le (u := u) (v := {4, 9}) (n := 2) (by decide) (b := d4) (fun h => of_decide_eq_true h)
  have c5 := cost_le (u := u) (v := {10}) (n := 1) (by decide) (b := d5) (fun h => of_decide_eq_true h)
  have c6 := cost_le (u := u) (v := {11}) (n := 1) (by decide) (b := d6) (fun h => of_decide_eq_true h)
  have c7 := cost_le (u := u) (v := {12}) (n := 1) (by decide) (b := d7) (fun h => of_decide_eq_true h)
  have c8 := cost_le (u := u) (v := {13}) (n := 1) (by decide) (b := d8) (fun h => of_decide_eq_true h)
  have c9 := cost_le (u := u) (v := {14}) (n := 1) (by decide) (b := d9) (fun h => of_decide_eq_true h)
  have c10 := cost_le (u := u) (v := {15, 20}) (n := 2) (by decide) e0
  have c11 := cost_le (u := u) (v := {16, 21}) (n := 2) (by decide) e1
  have c12 := cost_le (u := u) (v := {17, 22}) (n := 2) (by decide) e2
  have c13 := cost_le (u := u) (v := {18, 23}) (n := 2) (by decide) e3
  have c14 := cost_le (u := u) (v := {19, 24}) (n := 2) (by decide) e4
  have h1 := add_cost (v := {0, 5}) (w := {1, 6}) (by decide) c0 c1
  have h2 := add_cost (v := {0, 5} ∪ {1, 6}) (w := {2, 7}) (by decide) h1 c2
  have h3 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7}) (w := {3, 8}) (by decide) h2 c3
  have h4 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8}) (w := {4, 9}) (by decide) h3 c4
  have h5 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9}) (w := {10}) (by decide) h4 c5
  have h6 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10}) (w := {11}) (by decide) h5 c6
  have h7 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10} ∪ {11}) (w := {12}) (by decide) h6 c7
  have h8 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10} ∪ {11} ∪ {12}) (w := {13}) (by decide) h7 c8
  have h9 := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10} ∪ {11} ∪ {12} ∪ {13}) (w := {14}) (by decide) h8 c9
  have h11 := add_cost (v := {15, 20}) (w := {16, 21}) (by decide) c10 c11
  have h12 := add_cost (v := {15, 20} ∪ {16, 21}) (w := {17, 22}) (by decide) h11 c12
  have h13 := add_cost (v := {15, 20} ∪ {16, 21} ∪ {17, 22}) (w := {18, 23}) (by decide) h12 c13
  have h14 := add_cost (v := {15, 20} ∪ {16, 21} ∪ {17, 22} ∪ {18, 23}) (w := {19, 24}) (by decide) h13 c14
  rcases masks d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 with hl|ht|hs|hs|hs|hs|hs
  · left
    refine hl.trans (h9.trans (card_le_card ?_))
    have hl' : ({0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10} ∪ {11} ∪ {12} ∪ {13} ∪ {14} : Finset T) ⊆ univ.filter (fun i : T => i.val < 15) := by decide +kernel
    exact fun i hi => mem_filter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp (hl' (mem_inter.mp hi).1)).2⟩
  · right; left
    have htot := add_cost (v := {0, 5} ∪ {1, 6} ∪ {2, 7} ∪ {3, 8} ∪ {4, 9} ∪ {10} ∪ {11} ∪ {12} ∪ {13} ∪ {14}) (w := {15, 20} ∪ {16, 21} ∪ {17, 22} ∪ {18, 23} ∪ {19, 24}) (by decide) h9 h14
    exact ht.trans (htot.trans (card_le_card inter_subset_right))
  · right; right
    refine ⟨0, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star 0 = {0, 5} ∪ {4, 9} ∪ {10} ∪ {13} ∪ {15, 20} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e0 he)
  · right; right
    refine ⟨1, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star 1 = {0, 5} ∪ {1, 6} ∪ {11} ∪ {14} ∪ {16, 21} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e1 he)
  · right; right
    refine ⟨2, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star 2 = {1, 6} ∪ {2, 7} ∪ {10} ∪ {12} ∪ {17, 22} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e2 he)
  · right; right
    refine ⟨3, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star 3 = {2, 7} ∪ {3, 8} ∪ {11} ∪ {13} ∪ {18, 23} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e3 he)
  · right; right
    refine ⟨4, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star 4 = {3, 8} ∪ {4, 9} ∪ {12} ∪ {14} ∪ {19, 24} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e4 he)
end Loom
