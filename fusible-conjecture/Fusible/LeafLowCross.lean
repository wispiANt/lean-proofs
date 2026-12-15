-- `LeafLowCross`: the leaf LowCross of `ComparisonEnds`.
module

public import Fusible.ComparisonEnds

@[expose] public section

/-! A target base b ≥ 3/2 against a source base a < 3/2. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Comparison Lead tick_lead)
open StoppedSync (Counted)
noncomputable section

/-- A successor S b lies on no grid coarser than h(b)+1. -/
theorem succ_grid {b : ℚ} (fb : IsFusible b) {k : ℕ} (grid : EnxLimit.Grid (S b) k) :
    hmax b+1 ≤ k := by
  by_contra! small
  have g := gSub (gUp grid (by omega : k ≤ hmax b)) (Splits.gridF fb le_rfl)
  rw [show S b - b = 1/2^(hmax b+1) by unfold S gapOf; ring] at g
  exact Splits.not_grid_half _ g

/-- A limit landing a - b_K with K = h(a)+n+1 has height at least K (precision rises). -/
theorem landing_height {a : ℚ} {n : ℕ} (fa : IsFusible a)
    (fl : IsFusible (a - bit (hmax a+n+1))) : hmax a+n+1 ≤ hmax (a - bit (hmax a+n+1)) := by
  by_contra! small
  have g := gSub (Splits.gridF fa (show hmax a ≤ hmax a+n by omega))
    (Splits.gridF fl (show hmax (a - bit (hmax a+n+1)) ≤ hmax a+n by omega))
  rw [show a - (a - bit (hmax a+n+1)) = bit (hmax a+n+1) by ring] at g
  exact Floor.not_grid_bit _ g

/-- A grid holding a cell holds its base. -/
theorem grid_base {a : ℚ} {n e : ℕ} (fa : IsFusible a) (g : EnxLimit.Grid (cellR a n) e) :
    EnxLimit.Grid a e := by
  cases n with
  | zero =>
    have eq : cellR a 0 = a+1 := Theorem6.edge_zero a
    rw [eq] at g
    simpa using gSub g (gOne e)
  | succ n =>
    have p := positive_depth fa n
    have : hmax a+1+(n+1) ≤ e := le_of_not_gt fun h => p.2 _ h g
    exact Splits.gridF fa (by omega)

/-- From a pure cell over a base at least 3/2 the walk reaches the base 3/2
(it cannot skip 3/2: a successor has no occupied point strictly inside its gap, and
a limit departure lands on the next point of a grid that holds 3/2). -/
theorem walk_exists {a : ℚ} (fa : IsFusible a) (ha : 3/2 ≤ a) (n : ℕ) :
    ∃ m d L, Counted (3/2) m a n d L := by
  have f32 := PriceLaws.three_halves_data.1
  suffices aux : ∀ s : {y : ℚ // IsFusible y}, 3/2 ≤ s.val →
      ∀ n, ∃ m d L, Counted (3/2) m s.val n d L from aux ⟨a, fa⟩ ha n
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lo n
    rcases lo.eq_or_lt with eq | lt
    · rw [← eq]; exact ⟨n, 0, 0, .stop f32 (by norm_num)⟩
    by_cases hs : IsSucc s.val
    · obtain ⟨b, fb, e⟩ := hs
      have blo : (3/2 : ℚ) ≤ b := by
        by_contra! bad
        exact (succ_eq fb).2 _ f32 ⟨bad, by change (3/2 : ℚ) < b + gapOf b; rw [← e]; exact lt⟩
      obtain ⟨m, d, L, w⟩ := rec ⟨b, fb⟩
        (by change b < s.val; rw [e]; linarith [gapOf_pos b]) blo (n+1)
      rw [show s.val = S b from e]
      exact ⟨m, d+1, L, .succ fb (by linarith) w⟩
    · have gs : EnxLimit.Grid s.val (hmax s.val+n+1) := Splits.gridF s.property (by omega)
      have g32 : EnxLimit.Grid (3/2 : ℚ) (hmax s.val+n+1) :=
        L_comparisonends.grid_three_halves _ (by omega)
      have lb := gStep g32 gs lt
      have blo : (3/2 : ℚ) ≤ s.val - bit (hmax s.val+n+1) := by
        change (3/2 : ℚ) + bit (hmax s.val+n+1) ≤ s.val at lb; linarith
      have f : IsFusible (s.val - bit (hmax s.val+n+1)) :=
        limit_sub_grid s.property (by linarith) hs gs
      obtain ⟨m, d, L, w⟩ := rec ⟨_, f⟩ (sub_lt_self _ (bit_pos _)) blo 0
      exact ⟨m, d+1, L+1, .lim s.property hs (by linarith) w⟩

/-- (s ≤ e' + λ₀K), as an invariant of the counted walk stopped at 3/2 with
index m, so precision K = m+5. Precision never exceeds K; a walk spends at most
h(a)-4 + λK steps; and it spends at most t + λK steps, where t counts the initial
successors, bounded by every grid holding the start base ("by parity"). -/
theorem counted_bound {m : ℕ} {a : ℚ} {n d L : ℕ} (w : Counted (3/2) m a n d L) :
    ∃ t, hmax a+1+n ≤ m+5 ∧ d+4 ≤ hmax a + L*(m+5) ∧ d ≤ t + L*(m+5) ∧ t ≤ hmax a ∧
      ∀ g, EnxLimit.Grid a g → t ≤ g := by
  induction w with
  | stop fy lo =>
    have h4 := PriceLaws.three_halves_data.2
    exact ⟨0, by omega, by omega, by omega, by omega, fun _ _ => Nat.zero_le _⟩
  | @succ b n d L fb lo _ ih =>
    obtain ⟨t, prec, hd, hs, ht, hg⟩ := ih
    have hh : hmax (S b) = hmax b+1 := hmax_succ fb
    refine ⟨t+1, by omega, by omega, by omega, by omega, fun g gr => ?_⟩
    have := succ_grid fb gr
    omega
  | @lim a n d L fa ns lo _ ih =>
    obtain ⟨t, prec, hd, hs, ht, hg⟩ := ih
    have fl : IsFusible (a - bit (hmax a+n+1)) :=
      limit_sub_grid fa (by linarith [bit_pos (hmax a+n+1)]) ns
        (Splits.gridF fa (show hmax a ≤ hmax a+n+1 by omega))
    have up := landing_height fa fl
    have e : (L+1)*(m+5) = L*(m+5) + (m+5) := by ring
    exact ⟨0, by omega, by omega, by omega, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

/-- The price of the cell over 3/2 at index m (precision m+5). -/
theorem three_halves_cell {P : ℚ} (ih : IH P) (m : ℕ) (lt : cellR (3/2 : ℚ) m < P) :
    hmax (cellR (3/2 : ℚ) m) = (m+7)^2+1 := by
  rw [PriceLaws.cellR_eq, PriceLaws.three_halves_data.2] at lt ⊢
  exact (PriceLaws.three_halves_price ih (by omega) lt).trans (by ring)

/-- The y side. For y = 𝒞(b,k) with b ≥ 3/2, least depth e' and its stopped
synchronization `lead`, there are K and λ₀ with
h(y) - h(y') ≥ λ₀ + 2K + 5 and h(y') ≤ e' + λ₀K + (K+2)²+1. -/
theorem y_side {P b : ℚ} {k e : ℕ} (ih : IH P) (fb : IsFusible b) (b32 : 3/2 ≤ b)
    (gy : LeastGrid (cellR b k) e) (ep : 0 < e) (yP : cellR b k < P)
    (lead : Lead (cellR b k) (cellR b k - bit e)) :
    ∃ K l : ℕ, hmax (cellR b k - bit e) + l + 2*K + 5 ≤ hmax (cellR b k) ∧
      hmax (cellR b k - bit e) ≤ e + l*K + ((K+2)^2+1) := by
  have b1 : 1 ≤ b := by linarith
  have f32 := PriceLaws.three_halves_data.1
  have fy := L_comparisonends.cell_fus fb b1 k
  obtain ⟨a', i', -, -, fa', a1', eq, -, -⟩ := tick_lead fb b1 gy ep
  have gb := grid_base fb gy.1
  have y'P : cellR b k - bit e < P := by linarith [bit_pos e]
  by_cases h32 : (3/2 : ℚ) ≤ a'
  · -- general case: the y' walk stops at 3/2 after s steps and l limit departures
    obtain ⟨m, s, l, cw⟩ := walk_exists fa' h32 i'
    obtain ⟨t, -, -, hs, -, hg⟩ := counted_bound cw
    have ga' : EnxLimit.Grid a' e := by
      apply grid_base fa' (n := i')
      rw [← eq]
      exact gSub gy.1 (⟨1, by simp [Theorem6.bit]⟩ : EnxLimit.Grid (bit e) e)
    have te := hg e ga'
    have fy' : IsFusible (cellR b k - bit e) := by
      rw [eq]; exact L_comparisonends.cell_fus fa' a1' i'
    have tr : CellTrace 1 (cellR b k - bit e) s (cellR (3/2 : ℚ) m) := by
      rw [eq]; exact cw.trace.lower (by norm_num)
    obtain ⟨-, zP, hy'⟩ := CellTrace.price_below ih fy' y'P tr
    rw [three_halves_cell ih m zP] at hy'
    obtain ⟨t', j, path, clock, hj⟩ := lead a' (3/2) i' m s l fa' a1' f32 (by norm_num) eq cw
    obtain ⟨-, jP, hy⟩ := CellTrace.price_below ih fy yP (path.lower (by norm_num))
    rw [three_halves_cell ih j jP] at hy
    have sq : (m+8)^2 ≤ (j+7)^2 := Nat.pow_le_pow_left (by omega) 2
    have e1 : (m+8)^2 = (m+7)^2 + 2*m + 15 := by ring
    have e2 : (m+5+2)^2 = (m+7)^2 := by ring
    refine ⟨m+5, l, by omega, ?_⟩
    rw [e2]
    have : s ≤ e + l*(m+5) := by omega
    omega
  · -- edge case: b = 3/2, k = 0, y = 5/2, y' = 2 (the translate at equality has depth one)
    replace h32 : a' < 3/2 := lt_of_not_ge h32
    have sa : S a' ≤ 3/2 := by
      by_contra! bad
      exact (succ_eq fa').2 _ f32 ⟨h32, bad⟩
    have y'lt : cellR b k - bit e < 5/2 := by
      rw [eq]; linarith [(ReferenceBit.cell_bounds a' i').2]
    have ylo := (ReferenceBit.cell_bounds b k).1
    have beq : b = 3/2 := by
      by_contra ne
      have lt := lt_of_le_of_ne b32 (Ne.symm ne)
      have step := gStep (L_comparisonends.grid_three_halves e ep) gb lt
      change (3/2 : ℚ) + bit e ≤ b at step
      linarith
    subst beq
    cases k with
    | succ k =>
      exfalso
      have he : e = hmax (3/2 : ℚ)+1+k+1 := by
        have := L_comparisonends.lg_unique gy (positive_depth fb k); omega
      rw [he, ReferenceBit.cell_width, add_sub_cancel_right] at y'lt
      linarith [(ReferenceBit.cell_bounds (3/2 : ℚ) k).1]
    | zero =>
      have e1 : e = 1 := by
        have g := translate_depth.mp gy
        have := le_of_not_gt fun h => g.2 1 h (L_comparisonends.grid_three_halves 1 le_rfl)
        omega
      subst e1
      have h50 := three_halves_cell ih 0 yP
      norm_num at h50
      have two : cellR (3/2 : ℚ) 0 - bit 1 = 2 := by
        rw [show cellR (3/2 : ℚ) 0 = 3/2+1 from Theorem6.edge_zero _]; norm_num [Theorem6.bit]
      rw [two, Theorem6.LemmaT.hmax_two]
      refine ⟨1, 0, by omega, by norm_num⟩

/-- The x side, from the low-stage formulas: the increment at x
is at most 2I+5 and h(x') - j ≥ (I+2)² - I - 1. -/
theorem x_side {P a : ℚ} {I J i G : ℕ} (ih : IH P) (ha : a = 3/2 - bit (I+2) - bit (I+J+2))
    (g : LeastGrid (cellR a i) G) (lt : cellR a i < P) (G1 : 1 ≤ G) :
    ∃ inc, hmax (cellR a i - bit G) + inc = hmax (cellR a i) ∧ inc ≤ 2*I+5 ∧
      (I+2)^2 + G ≤ hmax (cellR a i - bit G) + I + 1 := by
  have hx := L_comparisonends.low_cell ih I J i (by rw [← ha]; exact lt)
  rw [← ha] at hx
  rcases L_comparisonends.low_inc ih ha g lt with
    ⟨n0, hG, h⟩ | ⟨n0, J0, hG, h⟩ | ⟨n0, J0, I0, hG, h⟩ | ⟨_, _, _, hG⟩
  · refine ⟨I+2, h, by omega, ?_⟩
    subst hG
    nlinarith
  · refine ⟨I+3, h, by omega, ?_⟩
    subst hG n0
    nlinarith
  · refine ⟨2*I+5, h, le_rfl, ?_⟩
    subst hG n0 J0
    nlinarith
  · omega

/-- LowCross, proved from `Comparison` alone. -/
theorem lowCross_proved : L_comparisonends.LowCross := by
  intro P F r a b N p q i k c ab al bl
  obtain ⟨fa, a1, wf⟩ := c.lf
  obtain ⟨fb, b1, wr⟩ := c.lr
  obtain ⟨pN, gx⟩ := lag_grid c.lf c.gf
  obtain ⟨qN, gy⟩ := lag_grid c.lr c.gr
  have xP : cellR a i < P := (L_comparisonends.trace_le wf.to_trace le_rfl).trans_lt c.fp
  have yP : cellR b k < P := (L_comparisonends.trace_le wr.to_trace le_rfl).trans_lt c.rp
  obtain ⟨I, J, ha⟩ := GainBounds.low_base_index ⟨a, fa, a1⟩ al
  change a = _ at ha
  have first := c.first
  have second := c.second
  have time := c.time
  have pos := c.positive
  obtain ⟨K, l, Y1, Y2⟩ := y_side c.ih fb bl gy (by omega) yP c.lead
  obtain ⟨inc, X1, X2, X3⟩ := x_side c.ih ha gx xP (by omega)
  have hl : l + 2*K + 1 ≤ 2*I := by omega
  have hq : (I+2)^2 ≤ l*K + (K+2)^2 + I + 2 := by omega
  obtain ⟨n', rfl⟩ : ∃ n', I = K + n' + 1 := ⟨I - K - 1, by omega⟩
  have hlk : l*K ≤ (2*n'+1)*K := Nat.mul_le_mul_right K (by omega)
  nlinarith

/-- `Integration.Low` with no open hypothesis: `ComparisonEnds`'s `low_proved` at this leaf. -/
theorem low_full : Integration.Low := L_comparisonends.low_proved lowCross_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross.lowCross_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross.low_full
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross.y_side
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross.counted_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_lowcross.walk_exists
