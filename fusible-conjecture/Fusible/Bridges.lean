module

public import Fusible.Medial

@[expose] public section

namespace FusibleNumber.Theorem6
open GapA2 Cell

/-- B1: a rise in the common prefix suffices for strict dominance. -/
theorem prefix_rise_limit {P : ℚ} {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P) (ih : IH P)
    {x y : Word} (hx : Valid x) (hy : Valid y) (hf : IsFusible (Point N x))
    (hl : Point N x < P) (h : Flat x y)
    (rise : ∀ (c : Cut N x) (d : Cut N y), ∃ i < min c.pre.length d.pre.length,
      x[i]?.getD 0 < y[i]?.getD 0) : Limit (Point N y) := by
  obtain ⟨dyn, flatBlock, dom, _⟩ := repaired_theorem6.2.2 P N hN hP ih
  by_cases hyt : IsFusible (Point N y - 1)
  · exact (dyn y hy).1 hyt |>.2
  by_cases hxt : IsFusible (Point N x - 1)
  · suffices IsFusible (Point N y - 1) from (hyt this).elim
    have eq (w : Word) : Point N w - 1 = Point (N-1) w := by
      simp only [Point, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    rw [eq] at hxt ⊢
    by_cases hn : 2 ≤ N - 1
    · have hc : (↑(N-1) : ℚ) < P := by rw [Nat.cast_sub (by omega)]; linarith
      have d := (repaired_theorem6.2.2 P (N-1) hn hc ih).2.2.1
      exact (d.1 x y hx hy (by rw [← eq]; linarith) hxt).1 h
    · have he : N - 1 = 1 := by omega
      rw [he] at hxt ⊢
      cases x with
      | nil => exact (hx.2 rfl).elim
      | cons a xs =>
        cases y with
        | nil => exact (hy.2 rfl).elim
        | cons b ys => exact (level_one_dominance hx.1 hy.1 h).1 hxt
  obtain ⟨c⟩ := (dyn x hx).2 hxt |>.1
  obtain ⟨d⟩ := (dyn y hy).2 hyt |>.1
  exact (dom.2 x y hx hy hl hf hxt hyt c d).2
    ((flatBlock x y hx hy hxt hyt c d h).2 (Or.inr (rise c d)))

/-- B2: append the block exits as walks, then pull the endpoint limit back. -/
theorem walk_two_block_limit {P b q m : ℚ} {i j l N : ℕ} {x y : Word}
    (hN : 2 ≤ N) (ih : IH P) (hb : IsFusible b) (hlt : b < P)
    (wb : Walk i b (Point N x)) (wq : Walk j q m) (wm : Walk l m (Point N y))
    (hx : Valid x) (hy : Valid y) (hxn : ¬ IsFusible (Point N x-1))
    (hyn : ¬ IsFusible (Point N y-1)) (c : Cut N x) (d : Cut N y)
    (hs : BlockStrict c d) : Limit q := by
  obtain ⟨bf, _, bl⟩ := wb.forward ih hlt hb
  have hp := (point_bounds hx).1.trans bl
  exact (wq.append wm).inverse_limit
    (((repaired_theorem6.2.2 P N hN hp ih).2.2.1.2 x y hx hy bl bf hxn hyn c d).2 hs)

/-- B3: replacing the last cut-prefix bit by a fusible lower-word edit at level
    two permits at most two replacement bits. The edit keeps the earlier bits. -/
theorem cut_two_edit_budget {P : ℚ} (hp : (2 : ℚ) < P) (ih : IH P)
    {k : ℕ} {r eps : Word} (hw : Valid (k :: r))
    (hn : ¬ IsFusible (Point 2 (k :: r)-1)) (c : Cut 2 (k :: r))
    (he : Valid (c.pre.dropLast ++ eps)) (hf : IsFusible (Point 1 (c.pre.dropLast ++ eps))) :
    eps.length ≤ 2 := by
  have htf : ¬ IsFusible (Point 1 (k :: r)) := by
    intro hh; apply hn
    convert hh using 1 <;> norm_num [Point] <;> ring
  have hfail : k + 2 < (k :: r).length := by
    by_contra! h
    exact htf ((level_one hw.1).1.mpr h)
  have rank := (repaired_theorem6.2.1 P 2 (by decide) (by exact_mod_cast hp) ih _ hw hn c
    (k+1) 0 (k :: r) (Failure.leaf hfail)).1
  have hlen : c.pre.dropLast.length = k := by rw [List.length_dropLast, rank]; omega
  have hk : 0 < k := hw.1.2 k (by simp)
  have hhead : (c.pre.dropLast ++ eps).head? = some k := by
    have hpre : c.pre.head? = some k := by
      cases hc : c.pre with
      | nil => rw [hc] at rank; simp at rank
      | cons j js => have hs := c.split; rw [hc] at hs; simp_all
    cases hc : c.pre with
    | nil => simp [hc] at hlen; omega
    | cons j js =>
      have hj : j = k := by simpa [hc] using hpre
      cases js with
      | nil => simp [hc] at hlen; omega
      | cons z zs => simp [hc, hj]
  have hbudget := (repaired_theorem6.1 _ he).1.mp hf
  have hs : startBit (c.pre.dropLast ++ eps) = k := by
    simp [startBit, hhead]
  rw [List.length_append, hlen, hs] at hbudget
  omega

#print axioms prefix_rise_limit
#print axioms walk_two_block_limit
#print axioms cut_two_edit_budget
end FusibleNumber.Theorem6
