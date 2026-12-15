module

public import Fusible.ReferenceBit
public import Fusible.CellSync
public import Fusible.FirstCellGrid

@[expose] public section

/-! Counted synchronization at an arbitrary pure visit, the cut-two
height gain and the replacement rule. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync
open GapA2 Cell EnxLimit Freeze ReferenceBit
open Theorem6 (bit bit_pos bit_le bit_lt Digits Ordered Point value endBit)
noncomputable section

/-- Count departures up to (and excluding) the specified visit to y at i.
The final two arguments are elapsed time and the number of limit departures.
The successor and limit constructors store exactly the old landing labels. -/
inductive Counted (y : ℚ) (i : ℕ) : ℚ → ℕ → ℕ → ℕ → Prop
  | stop (fy : IsFusible y) (lo : 1 ≤ y) : Counted y i y i 0 0
  | succ {b : ℚ} {n d L : ℕ} (fb : IsFusible b) (lo : 1 ≤ b)
      (tail : Counted y i b (n+1) d L) : Counted y i (S b) n (d+1) L
  | lim {a : ℚ} {n d L : ℕ} (fa : IsFusible a) (ns : ¬ IsSucc a)
      (lo : 1 ≤ a - bit (hmax a+n+1))
      (tail : Counted y i (a - bit (hmax a+n+1)) 0 d L) :
      Counted y i a n (d+1) (L+1)

theorem landing {a : ℚ} (fa : IsFusible a) (n : ℕ) :
    T (cellR a n) = cellR (a - bit (hmax a+n+1)) 0 := by
  rw [T_cellR fa]
  unfold cellR gapOf bit
  ring

theorem Counted.trace {a y : ℚ} {n d i L : ℕ} (w : Counted y i a n d L) :
    CellTrace 2 (cellR a n) d (cellR y i) := by
  induction w with
  | stop => exact .nil _
  | @succ b n d L fb lo _ rec =>
    have one : 1 ≤ S b := by unfold S; linarith [gapOf_pos b]
    apply CellTrace.step (by linarith [(cell_bounds (S b) n).1])
    rwa [successor_move fb]
  | @lim a n d L fa _ lo _ rec =>
    apply CellTrace.step (by linarith [(cell_bounds a n).1, bit_pos (hmax a+n+1)])
    rwa [landing fa]

theorem Counted.append {a y z : ℚ} {n d i L k q M : ℕ}
    (w : Counted y i a n d L) (v : Counted z k y i q M) :
    Counted z k a n (d+q) (L+M) := by
  induction w with
  | stop => simpa using v
  | succ fb lo _ rec => simpa only [Nat.succ_add] using Counted.succ fb lo rec
  | lim fa ns lo _ rec => simpa only [Nat.succ_add] using Counted.lim fa ns lo rec

/-- Recover the counted pure prefix from the actual T trace. Even the last
landing has base at least one, by the endpoint hypothesis in trace_start. -/
theorem count_trace {a y : ℚ} {n d i : ℕ} (fa : IsFusible a) (fy : IsFusible y)
    (y1 : 1 ≤ y) (walk : CellTrace 2 (cellR a n) d (cellR y i)) :
    ∃ L, Counted y i a n d L := by
  induction d generalizing a n with
  | zero =>
    obtain ⟨rfl, rfl⟩ := cell_unique fa fy (show cellR a n = cellR y i from walk.at_end)
    exact ⟨0, .stop fa y1⟩
  | succ d rec =>
    cases walk with
    | step start tail =>
      by_cases hs : IsSucc a
      · obtain ⟨b, fb, eq⟩ := hs
        change a = S b at eq
        subst a
        rw [successor_move fb] at tail
        have lo := cell_base_le fb R2.one_fus (n := n+1) (by linarith [trace_start y1 tail])
        obtain ⟨L, w⟩ := rec fb tail
        exact ⟨L, .succ fb lo w⟩
      · have a1 := cell_base_le fa R2.one_fus (n := n) (by linarith)
        have g : EnxLimit.Grid a (hmax a+n+1) := Splits.gridF fa (by omega)
        have fb : IsFusible (a - bit (hmax a+n+1)) := limit_sub_grid fa (by linarith) hs g
        rw [landing fa] at tail
        have lo := cell_base_le fb R2.one_fus (n := 0) (by linarith [trace_start y1 tail])
        obtain ⟨L, w⟩ := rec fb tail
        exact ⟨L+1, .lim fa hs lo w⟩

/-- Each old limit departure takes at least e+1 new steps. The additional
index lead at its landing can be used throughout the remaining prefix. -/
theorem counted_stopped_sync {a y : ℚ} {n d i L : ℕ}
    (walk : Counted y i a n d L) (e : ℕ) :
    ∃ D j, CellTrace 2 (cellR a (n+e)) D (cellR y j) ∧ d + e*L ≤ D ∧ i+e ≤ j := by
  induction walk generalizing e with
  | stop => exact ⟨0, i+e, .nil _, by simp, le_rfl⟩
  | @succ b n d L fb lo _ rec =>
    obtain ⟨D, j, path, clock, lead⟩ := rec e
    have one : 1 ≤ S b := by unfold S; linarith [gapOf_pos b]
    refine ⟨D+1, j, .step (by linarith [(cell_bounds (S b) (n+e)).1]) ?_, by omega, lead⟩
    rwa [successor_move fb, show n+e+1 = n+1+e by omega]
  | @lim a n d L fa ns lo _ rec =>
    let K := hmax a+n+1
    have g : EnxLimit.Grid a K := Splits.gridF fa (by unfold K; omega)
    have pos : 0 < a := by linarith [bit_pos (hmax a+n+1)]
    obtain ⟨t, m, _, path, _, gain, steps⟩ :=
      counted_cell_erasure fa pos (n+e) K g (by unfold K; omega) (fun h => (ns h).elim)
    have em : e ≤ m := by unfold K at gain; omega
    have et : e+1 ≤ t := by have h := steps ns; unfold K at h; omega
    obtain ⟨D, j, rest, clock, lead⟩ := rec m
    rw [Nat.zero_add] at rest
    have cut : (2:ℚ) ≤ a - bit K + 1 := by unfold K; linarith
    have carry := Nat.mul_le_mul_right L em
    exact ⟨t+D, j, (path.lower cut).append rest, by rw [Nat.mul_succ]; omega, by omega⟩

/-- Delete precisely the final step from base 1. Its precision is the
landing grade and the number of counted limit departures does not change. -/
theorem gate_prefix {a : ℚ} {n d J L : ℕ} (w : CellItinerary 2 a n d J L) :
    ∃ t i, d = t+1 ∧ J = hmax 1+1+i ∧ Counted 1 i a n t L := by
  induction w with
  | gate n =>
    rw [show (↑(2:ℕ) : ℚ)-1 = 1 by norm_num]
    exact ⟨0, n, rfl, rfl, .stop R2.one_fus le_rfl⟩
  | succ fb lo _ rec =>
    obtain ⟨t, i, rfl, rfl, tail⟩ := rec
    rw [show (↑(2:ℕ) : ℚ)-1 = 1 by norm_num] at lo
    exact ⟨t+1, i, rfl, rfl, .succ fb lo tail⟩
  | lim fa ns lo _ rec =>
    obtain ⟨t, i, rfl, rfl, tail⟩ := rec
    rw [show (↑(2:ℕ) : ℚ)-1 = 1 by norm_num] at lo
    exact ⟨t+1, i, rfl, rfl, .lim fa ns lo tail⟩

theorem gate_price (J : ℕ) : hmax (Dp 2 J) = 2*J+2 := by
  rcases Nat.eq_zero_or_pos J with rfl | pos
  · norm_num [Dp, R2.hmax_one_eq]
  have w : Digits [J] := by simp [Digits, Ordered, pos]
  have eq : Point 1 [J] = Dp 2 J := by norm_num [Point, Dp, bit]
  have law := Theorem6.level_one_height w
  have price := law.2.2 (law.1.mpr (by simp))
  simpa [eq, endBit] using price

/-- (8). Only the two drop prices use IH, each strictly below P. -/
theorem cell_height_gain {P a : ℚ} {n d J L : ℕ} (ih : IH P)
    (walk : CellItinerary 2 a n d J L) (e : ℕ)
    (old : IsFusible (cellR a n)) (op : cellR a n < P)
    (new : IsFusible (cellR a (n+e))) (np : cellR a (n+e) < P) :
    hmax (cellR a n) + e*(L+2) ≤ hmax (cellR a (n+e)) := by
  obtain ⟨D, K, drop, clock, grade⟩ := counted_cell_sync (by decide) walk e
  have h : (1:ℚ) ≤ (↑(2:ℕ) : ℚ) := by norm_num
  have left := (priceC h (walk.to_drop (by decide)) ih old op).2
  have right := (priceC h drop ih new np).2
  rw [gate_price] at left right
  rw [Nat.mul_add]
  omega

/-! Paying for the jump out of a translate. -/

/-- The h(a) distinct marks 3/2 - bit q for 2 ≤ q ≤ h(a)+1
already lie on the initial grid, even from index zero. -/
theorem high_marks {a : ℚ} {n d J L : ℕ} (high : 3/2 ≤ a)
    (walk : CellItinerary 2 a n d J L) : hmax a ≤ L := by
  classical
  let f := fun r : ℕ => (3:ℚ)/2 - bit (r+2)
  have inc : StrictMono f := by
    intro r s rs
    exact sub_lt_sub_left (bit_lt (by omega : r+2 < s+2)) _
  have count := marked_limit_count (by decide) walk ((Finset.range (hmax a)).image f) (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have lt := Finset.mem_range.mp hr
    have small := bit_lt (by omega : 1 < r+2)
    rw [show bit 1 = 1/2 by norm_num [bit]] at small
    unfold f
    refine ⟨RunLow32.Y_fus _, RunLow32.Y_not_succ _ (by omega), ?_,
      by linarith [bit_pos (r+2)], ?_⟩
    · rw [show (↑(2:ℕ) : ℚ)-1 = 1 by norm_num]
      linarith
    · exact gSub (RunLow32.grid_three_halves (by omega)) (gPow (r+2) _ (by omega)))
  simpa [Finset.card_image_of_injective _ inc.injective] using count

/-- Below 3/2 and above 1 the deficit word starts at 1 and is
nonsingleton. Its last position is at most any grid exponent j for a. -/
theorem low_height {a : ℚ} {j : ℕ} (fa : IsFusible a)
    (lo : 1 < a) (hi : a < 3/2) (ga : EnxLimit.Grid a j) : hmax a ≤ j+1 := by
  have grid : EnxLimit.Grid (2-a) (0+j) := by
    rw [Nat.zero_add]
    exact gSub (gUp (n := 0) ⟨2, by norm_num⟩ (Nat.zero_le j)) ga
  obtain ⟨w, ord, eq, bounds⟩ := Theorem6.digits_of_grid j 0 (2-a) grid (by linarith)
    (by norm_num [bit]; linarith)
  cases w with
  | nil => simp only [Theorem6.value_nil] at eq; linarith
  | cons k r =>
    have hk := (bounds k (by simp)).1
    have k1 : k = 1 := by
      by_contra ne
      have small := bit_le (by omega : 2 ≤ k)
      rw [show bit 2 = 1/4 by norm_num [bit]] at small
      linarith [(Theorem6.head_bounds ord).2]
    subst k
    have length : 2 ≤ (1::r).length := by
      cases r with
      | nil => norm_num [bit] at eq; linarith
      | cons => simp
    have last := (bounds _ (Theorem6.endBit_mem (by simp : (1::r) ≠ []))).2
    have digits : Digits (1::r) := ⟨ord, fun b h => (bounds b h).1⟩
    have point : Point 1 (1::r) = a := by unfold Point; rw [eq, Nat.cast_one]; ring
    have law := (Theorem6.level_one_height digits).2.2
    rw [point, if_neg (by omega)] at law
    have price := law fa
    omega

/-- The excess of h(a) over a grid exponent of a is covered by actual
limit departures. In the low range positive excess forces a itself to count. -/
theorem translate_credit {a : ℚ} {j n d J L : ℕ} (fa : IsFusible a)
    (lo : 1 < a) (ga : EnxLimit.Grid a j) (walk : CellItinerary 2 a n d J L) :
    hmax a ≤ j + L := by
  rcases le_or_gt (3/2 : ℚ) a with high | low
  · have := high_marks high walk
    omega
  have bound := low_height fa lo low ga
  by_cases excess : j < hmax a
  · have ns := RunLow32.not_succ_of_grid (by omega : hmax a = j+1) ga
    have count := marked_limit_count (by decide) walk {a} (by
      intro x hx
      obtain rfl : x = a := Finset.mem_singleton.mp hx
      exact ⟨fa, ns, by norm_num; exact lo, le_rfl, gUp ga (by omega)⟩)
    rw [Finset.card_singleton] at count
    omega
  omega

theorem base_grid {a : ℚ} {i j : ℕ} (fa : IsFusible a)
    (grid : EnxLimit.Grid (cellR a i) j) :
    EnxLimit.Grid a j ∧ (0 < i → hmax a+1+i ≤ j) := by
  rcases lt_or_ge j (hmax a+1+i) with lt | ge
  · obtain ⟨zero, ga, _⟩ := excess_translate fa grid lt
    exact ⟨ga, by omega⟩
  exact ⟨Splits.gridF fa (by omega), fun _ => ge⟩

/-- The reference reaches a with enough precision. At equal base it
must supply reduced depth. At strict excess, precision suffices even for a
translated reference, since a strict grid visit forces positive index. -/
theorem align_visit {a y : ℚ} {i j k B : ℕ} (fa : IsFusible a) (fy : IsFusible y)
    (a1 : 1 ≤ a) (target : EnxLimit.Grid (cellR a i) j)
    (budget : j ≤ B)
    (atVisit : (a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B)) :
    ∃ q m, CellTrace 2 (cellR y k) q (cellR a m) ∧ i ≤ m ∧
      B ≤ hmax a+1+m ∧ (m = 0 → B = j) ∧ (a < y → 0 < q) := by
  obtain ⟨ga, positive⟩ := base_grid fa target
  suffices find : ∃ q m, CellTrace 2 (cellR y k) q (cellR a m) ∧
      B ≤ hmax a+1+m ∧ (m = 0 → B = j) by
    obtain ⟨q, m, path, prec, zero⟩ := find
    have lead : i ≤ m := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      · have := positive hi
        omega
    refine ⟨q, m, path, lead,
      prec, zero, ?_⟩
    intro lt
    by_contra! bad
    have eq : q = 0 := by omega
    subst q
    have same := cell_unique fy fa (show cellR y k = cellR a m from path.at_end)
    exact (ne_of_lt lt) same.1.symm
  rcases atVisit with ⟨lt, rfl⟩ | ⟨same, least⟩
  · obtain ⟨q, m, path, prec, pos⟩ :=
      grid_visit_trace fa fy fa.nonneg lt.le k j ga (by omega)
    exact ⟨q, m, path.lower (by linarith), by omega, by
      intro zero
      have := pos lt
      omega⟩
  · subst y
    refine ⟨0, k, .nil _, ?_, ?_⟩
    · by_contra! lt
      exact least.2 _ lt (cell_grid fa k)
    · intro zero
      subst k
      by_contra ne
      have tr : cellR a 0 = a+1 := by unfold cellR; ring
      apply least.2 j (by omega)
      rw [tr]
      exact gAdd ga (gOne _)

/-- Price enough to cover the change of reduced depth. The exceptional
translate on 1 is excluded only at the old endpoint. -/
theorem depth_gain {P a : ℚ} {i j m B : ℕ} (ih : IH P)
    (fa : IsFusible a) (a1 : 1 ≤ a) (gate : a = 1 → 0 < i)
    (target : EnxLimit.Grid (cellR a i) j)
    (lead : i ≤ m) (prec : B ≤ hmax a+1+m) (zero : m = 0 → B = j)
    (old : IsFusible (cellR a i)) (op : cellR a i < P)
    (new : IsFusible (cellR a m)) (np : cellR a m < P) :
    hmax (cellR a i) + B ≤ hmax (cellR a m) + j := by
  obtain ⟨ga, positive⟩ := base_grid fa target
  obtain ⟨d, J, L, walk⟩ :=
    counted_itinerary (by decide : 1 ≤ 2) fa (by norm_num; exact a1) i
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le lead
  have price := cell_height_gain ih walk e old op new np
  rw [Nat.mul_add] at price
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · have := zero rfl
      omega
    have strict : 1 < a := lt_of_le_of_ne a1 (fun eq => by have := gate eq.symm; omega)
    have mark := translate_credit fa strict ga walk
    have payment : L ≤ e*L := by simpa using Nat.mul_le_mul_right L he
    omega
  · have := positive hi
    omega

/-- No canonical step from the priced region lands at 2. For a base
above 1 use grid spacing, otherwise the strict upper bound suffices. -/
theorem image_ne_two {x : ℚ} (hx : 1 ≤ x) : T x ≠ 2 := by
  have upper : T x < base x + 1 := (descent_value (strip_spec hx)).2.2.2.1.2
  intro eq
  have above := T_gt_of_base (C := 2) hx (by norm_num; linarith)
  norm_num [eq] at above

theorem trace_ne_two {x z : ℚ} {p : ℕ} (path : CellTrace 1 x p z) (ne : x ≠ 2) :
    z ≠ 2 := by
  induction path with
  | nil => exact ne
  | step hx _ rec => exact rec (image_ne_two hx)

/-- (9), with a strict bonus for the extra step from a higher base.
The operand's strict prefix gives the depth j = N-p. The reference
prefix can already contain pure steps. No infinite-rank assumption is needed. -/
theorem replacement {P F r a y : ℚ} {N p i s k B : ℕ} (ih : IH P)
    (ff : IsFusible F) (fp : F < P) (f2 : 2 < F) (depth : LeastGrid F N)
    (fr : IsFusible r) (rp : r < P)
    (fa : IsFusible a) (a1 : 1 ≤ a) (fy : IsFusible y)
    (op : InteriorPrefix F p (cellR a i)) (visit : CellTrace 1 r s (cellR y k))
    (atVisit : (a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B))
    (enough : N-p ≤ B) (time : N ≤ s+B) :
    hmax F ≤ hmax r ∧ (a < y → hmax F < hmax r) := by
  obtain ⟨pn, least⟩ := op.grid depth
  have gate : a = 1 → 0 < i := by
    intro eq
    by_contra! bad
    have zero : i = 0 := by omega
    apply trace_ne_two op.to_trace (ne_of_gt f2)
    rw [eq, zero]
    unfold cellR
    ring
  obtain ⟨q, m, path, lead, prec, zero, extra⟩ :=
    align_visit fa fy a1 least.1 enough atVisit
  obtain ⟨old, oldP, left⟩ := CellTrace.price_below ih ff fp op.to_trace
  have full := visit.append (path.lower (by norm_num : (1:ℚ) ≤ 2))
  obtain ⟨new, newP, right⟩ := CellTrace.price_below ih fr rp full
  have gain := depth_gain ih fa a1 gate least.1 lead prec zero old oldP new newP
  exact ⟨by omega, fun lt => by have := extra lt; omega⟩

/-- Apply (9) directly to a normalized split. Only the visits, depth
and budgets remain inputs beyond the row and smaller Good. -/
theorem replacement_row {C : ℕ} {P v F g a y : ℚ} {n N p i s k B : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (depth : LeastGrid F N)
    (fa : IsFusible a) (a1 : 1 ≤ a) (fy : IsFusible y)
    (op : InteriorPrefix F p (cellR a i))
    (visit : CellTrace 2 (ref P v n) s (cellR y k))
    (atVisit : (a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B))
    (enough : N-p ≤ B) (time : N ≤ s+B) :
    hmax F ≤ hmax (ref P v n) := by
  have f2 : 2 < F := by
    have high := row.high.1
    unfold Z at high
    linarith [row.band, gapOf_pos v]
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  have rp : ref P v n < P := (descent_value row.iv).2.2.2.2
  have fp := (reference_bracket row ih).1.trans rp
  exact (replacement ih row.split.left fp f2 depth fr rp fa a1 fy op
    (visit.lower (by norm_num)) atVisit enough time).1

end
end FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.landing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.Counted.trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.Counted.append
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.count_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.counted_stopped_sync
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.gate_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.gate_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.cell_height_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.high_marks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.low_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.translate_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.base_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.align_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.depth_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.image_ne_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.trace_ne_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.replacement
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StoppedSync.replacement_row
