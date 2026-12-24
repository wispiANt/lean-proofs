module

public import Chains.Statement
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! Closed polygons as lists: shoelace sums, dropping a corner, and the deformation lemma.
`turn_affine`, `strict_of_consecutive` and `deform` are used in place of a
compactness and sliding argument. They hold for arbitrary points of the plane.

`turn` and its symmetry lemmas are adapted from our even proof, EvenHulls/CutsFan.lean. -/

@[expose] public section

noncomputable section
namespace Chains
open List

theorem turn_cyc (a b c : Point) : turn a b c = turn b c a := by simp [turn, det]; ring

theorem turn_swap (a b c : Point) : turn a b c = -turn b a c := by simp [turn, det]; ring

@[simp] theorem turn_left (a b : Point) : turn a a b = 0 := by simp [turn, det]
@[simp] theorem turn_mid (a b : Point) : turn a b a = 0 := by simp [turn, det]
@[simp] theorem turn_right (a b : Point) : turn a b b = 0 := by simp [turn, det]; ring

/-! ### Shoelace sums -/

theorem chain_append (l : List Point) (b : Point) (r : List Point) :
    chain (l ++ b :: r) = chain (l ++ [b]) + chain (b :: r) := by
  induction l with
  | nil => simp [chain]
  | cons a l ih =>
    cases l with
    | nil => simp [chain]
    | cons c l => simp only [cons_append, chain] at ih ⊢; rw [ih]; ring

theorem area2_append (l r : List Point) : area2 (l ++ r) = area2 (r ++ l) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases r with
    | nil => simp
    | cons b r =>
      have h1 := chain_append (a :: l) b (r ++ [a])
      have h2 := chain_append (b :: r) a (l ++ [b])
      simp only [cons_append] at h1 h2
      simp only [area2, cons_append, append_assoc]
      rw [h1, h2]; ring

theorem isRotated_split {α : Type*} {L M : List α} (h : L ~r M) :
    ∃ l r, L = l ++ r ∧ M = r ++ l := by
  obtain ⟨n, hn, rfl⟩ := isRotated_iff_mod.mp h
  exact ⟨L.take n, L.drop n, (take_append_drop n L).symm, rotate_eq_drop_append_take hn⟩

theorem area2_rotated {L M : List Point} (h : L ~r M) : area2 L = area2 M := by
  obtain ⟨l, r, rfl, rfl⟩ := isRotated_split h
  exact area2_append l r

theorem area2_drop (x y z : Point) (l : List Point) :
    area2 (x :: y :: z :: l) = area2 (x :: z :: l) + turn x y z := by
  simp only [area2, chain, cons_append, turn, det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem area2_short {l : List Point} (h : l.length ≤ 2) : area2 l = 0 := by
  match l, h with
  | [], _ => rfl
  | [a], _ => simp [area2, chain, det]; ring
  | [a, b], _ => simp [area2, chain, det]; ring

/-! ### Rotations and triples -/
section Triples
variable {α : Type*}

theorem triple_rotated {R : α → α → α → Prop} (hR : ∀ a b c, R a b c → R b c a) {L M : List α}
    (hr : L ~r M) (h : ∀ a b c, [a,b,c] <+ L → R a b c) :
    ∀ a b c, [a,b,c] <+ M → R a b c := by
  obtain ⟨l, r, rfl, rfl⟩ := isRotated_split hr
  intro a b c hs
  obtain ⟨s, u, he, hs, hu⟩ := sublist_append_iff.mp hs
  have hh := hu.append hs
  match s, he with
  | [], he => obtain rfl : u = [a,b,c] := by simpa using he.symm
              exact h _ _ _ (by simpa using hh)
  | [_], he => simp only [cons_append, nil_append, cons.injEq] at he
               obtain ⟨rfl, rfl⟩ := he
               exact hR _ _ _ (hR _ _ _ (h _ _ _ (by simpa using hh)))
  | [_,_], he => simp only [cons_append, nil_append, cons.injEq] at he
                 obtain ⟨rfl, rfl, rfl⟩ := he
                 exact hR _ _ _ (h _ _ _ (by simpa using hh))
  | [_,_,_], he => simp only [cons_append, nil_append, cons.injEq] at he
                   obtain ⟨rfl, rfl, rfl, rfl⟩ := he
                   exact h _ _ _ (by simpa using hh)
  | _ :: _ :: _ :: _ :: _, he => simp at he

theorem sublist_rotated {L M N : List α} (hr : L ~r M) (h : N <+ M) : ∃ K, K <+ L ∧ K ~r N := by
  obtain ⟨l, r, rfl, rfl⟩ := isRotated_split hr
  obtain ⟨s, u, rfl, hs, hu⟩ := sublist_append_iff.mp h
  exact ⟨u ++ s, hu.append hs, isRotated_append⟩

theorem triple_split {a b c : α} {L : List α} (h : [a,b,c] <+ L) :
    ∃ l0 l1 l2 l3, L = l0 ++ a :: (l1 ++ b :: (l2 ++ c :: l3)) := by
  obtain ⟨r1, r2, rfl, ha, h⟩ := cons_sublist_iff.mp h
  obtain ⟨r3, r4, rfl, hb, h⟩ := cons_sublist_iff.mp h
  have hc : c ∈ r4 := by simpa using h
  obtain ⟨p, p', rfl⟩ := append_of_mem ha
  obtain ⟨q, q', rfl⟩ := append_of_mem hb
  obtain ⟨s, s', rfl⟩ := append_of_mem hc
  exact ⟨p, p' ++ q, q' ++ s, s', by simp⟩

theorem plucker (a b c d : Point) :
    det a b * det c d - det a c * det b d + det a d * det b c = 0 := by simp only [det]; ring

/-- Weakly convex, and every three neighbours turn left: strictly convex. -/
theorem strict_of_consecutive {p : α → Point} {L : List α}
    (weak : ∀ a b c, [a,b,c] <+ L → 0 ≤ turn (p a) (p b) (p c))
    (cons : ∀ x y z l, L ~r x :: y :: z :: l → 0 < turn (p x) (p y) (p z)) :
    ∀ a b c, [a,b,c] <+ L → 0 < turn (p a) (p b) (p c) := by
  have wk : ∀ {M}, L ~r M → ∀ a b c, [a,b,c] <+ M → 0 ≤ turn (p a) (p b) (p c) := fun h =>
    triple_rotated (R := fun a b c => 0 ≤ turn (p a) (p b) (p c))
      (fun a b c h => by rwa [← turn_cyc]) h weak
  -- all corners lie strictly to the left of every edge
  have side : ∀ b b' l, L ~r b :: b' :: l → ∀ a ∈ l, 0 < turn (p b) (p b') (p a) := by
    intro b b' l hr a ha
    obtain ⟨u, v, rfl⟩ := append_of_mem ha
    rcases u with _ | ⟨d, u⟩
    · exact cons _ _ _ _ hr
    rcases eq_nil_or_concat v with rfl | ⟨v, c, rfl⟩
    · have := cons a b b' (d :: u) (hr.trans (by
        simpa using (isRotated_append (l := b :: b' :: d :: u) (l' := [a]))))
      rwa [turn_cyc] at this
    have h1 := cons _ _ _ _ hr
    have h2 := cons c b b' (d :: u ++ a :: v) (hr.trans (by
      simpa using (isRotated_append (l := b :: b' :: d :: u ++ a :: v) (l' := [c]))))
    rw [turn_cyc] at h2
    have h3 := wk hr b b' a (by simp)
    have h4 := wk hr b' a c (by
      refine Sublist.cons _ (Sublist.cons_cons _ (Sublist.cons _ ?_))
      exact (nil_sublist u).append (Sublist.cons_cons _ (by simp)))
    have h5 := wk hr b d a (by simp)
    refine lt_of_le_of_ne h3 fun h0 => ?_
    have hp := plucker (p b' - p b) (p d - p b) (p a - p b) (p c - p b)
    have e4 : turn (p b') (p a) (p c) = det (p a - p b) (p c - p b)
        + turn (p b) (p b') (p a) - turn (p b) (p b') (p c) := by simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
    change 0 < det (p b' - p b) (p d - p b) at h1
    change 0 < det (p b' - p b) (p c - p b) at h2
    change 0 ≤ det (p d - p b) (p a - p b) at h5
    change 0 = det (p b' - p b) (p a - p b) at h0
    simp only [turn] at e4 h4
    rw [← h0] at hp e4
    nlinarith [mul_pos h1 h2, mul_nonneg h2.le h5]
  intro a b c hs
  obtain ⟨l0, l1, l2, l3, hL⟩ := triple_split hs
  have hr : L ~r a :: (l1 ++ b :: (l2 ++ c :: (l3 ++ l0))) := by
    simpa [hL] using (isRotated_append (l := l0) (l' := a :: (l1 ++ b :: (l2 ++ c :: l3))))
  generalize l3 ++ l0 = l4 at hr
  have w := wk hr
  refine lt_of_le_of_ne (weak _ _ _ hs) fun h0 => ?_
  change 0 = det (p b - p a) (p c - p a) at h0
  rcases l2 with _ | ⟨b', l2⟩
  · have := side b c (l4 ++ a :: l1) (hr.trans (by
      simpa using (isRotated_append (l := a :: l1) (l' := b :: c :: l4)))) a (by simp)
    rw [turn_cyc, turn_cyc] at this
    exact this.ne h0
  rcases l4 with _ | ⟨c', l4⟩
  · rcases eq_nil_or_concat l1 with rfl | ⟨l1, b'', rfl⟩
    · have := cons c a b (b' :: l2) (hr.trans (by
        simpa using (isRotated_append (l := a :: b :: b' :: l2) (l' := [c]))))
      rw [turn_cyc] at this
      exact this.ne h0
    · obtain ⟨l2', d, hd⟩ : ∃ l d, b' :: l2 = l ++ [d] := by
        rcases eq_nil_or_concat (b' :: l2) with h | ⟨l, d, h⟩
        · simp at h
        · exact ⟨l, d, by simpa using h⟩
      rw [hd] at hr w
      have h1 := side b'' b (l2' ++ d :: c :: a :: l1) (hr.trans (by
        simpa using (isRotated_append (l := a :: l1) (l' := b'' :: b :: (l2' ++ [d, c]))))) a (by simp)
      have h2 := side d c (a :: l1 ++ b'' :: b :: l2') (hr.trans (by
        simpa using (isRotated_append (l := a :: l1 ++ b'' :: b :: l2') (l' := [d, c])))) a (by simp)
      have h3 := w a b'' c (Sublist.cons_cons _
        (Sublist.append (l₁ := [b'']) (r₁ := [c]) (by simp) (by simp)))
      have h4 := w a b d (by
        refine Sublist.cons_cons _ ((nil_sublist _).append (Sublist.cons_cons _ ?_))
        simp)
      rw [turn_cyc, turn_cyc] at h1 h2
      have hp := plucker (p b'' - p a) (p b - p a) (p d - p a) (p c - p a)
      simp only [turn] at h1 h2 h3 h4
      rw [← h0] at hp
      nlinarith [mul_pos h1 h2, mul_nonneg h3 h4]
  · have h1 := side b b' (l2 ++ c :: c' :: l4 ++ a :: l1) (hr.trans (by
      simpa using (isRotated_append (l := a :: l1) (l' := b :: b' :: (l2 ++ c :: c' :: l4))))) a (by simp)
    have h2 := side c c' (l4 ++ a :: l1 ++ b :: b' :: l2) (hr.trans (by
      simpa using (isRotated_append (l := a :: l1 ++ b :: b' :: l2) (l' := c :: c' :: l4)))) a (by simp)
    have h3 := w a b c' (by
      refine Sublist.cons_cons _ ((nil_sublist _).append (Sublist.cons_cons _ (Sublist.cons _ ?_)))
      exact (nil_sublist _).append (by simp))
    have h4 := w a b' c (by
      refine Sublist.cons_cons _ ((nil_sublist _).append (Sublist.cons _ (Sublist.cons_cons _ ?_)))
      exact (nil_sublist _).append (by simp))
    rw [turn_cyc, turn_cyc] at h1 h2
    have hp := plucker (p b - p a) (p b' - p a) (p c - p a) (p c' - p a)
    simp only [turn] at h1 h2 h3 h4
    rw [← h0] at hp
    nlinarith [mul_pos h1 h2, mul_nonneg h3 h4]

end Triples
end Chains
