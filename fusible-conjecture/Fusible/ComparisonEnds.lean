-- `ComparisonEnds`: the Different, High and Low slots of `Integration`.
module

public import Fusible.Integration
public import Fusible.S3Link
public import Fusible.Gain
public import Fusible.PriceLaws
public import Fusible.Floor

@[expose] public section
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Comparison Different High Low)
noncomputable section

theorem lg_unique {x : ℚ} {k m : ℕ} (a : LeastGrid x k) (b : LeastGrid x m) : k = m := by
  rcases lt_trichotomy k m with lt | eq | gt
  · exact (b.2 _ lt a.1).elim
  · exact eq
  · exact (a.2 _ gt b.1).elim

/-- A trace above floor 1 never rises. -/
theorem trace_le {f x z : ℚ} {d : ℕ} (w : CellTrace f x d z) (f1 : 1 ≤ f) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step h _ ih => exact ih.trans (TheoremC.T_lt (f1.trans h)).le

/-- Every cell over an occupied base at least 1 is occupied. -/
theorem cell_fus {a : ℚ} (fa : IsFusible a) (a1 : 1 ≤ a) : ∀ n, IsFusible (cellR a n)
  | 0 => by
    have f1 : IsFusible (a + 1) := by
      have := (orderedOmegaDerivative_bottom omegaBaseOne 0 fa a1).infinite 0
      rwa [Theorem6.edge_zero] at this
    show IsFusible (Theorem6.edge a 0)
    rwa [Theorem6.edge_zero]
  | n+1 => (S3Link.edge_fusion fa a1 n).1

/-- (8): below P, each index step of a cell over a base at least 1 costs at least two. -/
theorem index_gain {P a : ℚ} {n e : ℕ} (ih : IH P) (fa : IsFusible a) (a1 : 1 ≤ a)
    (top : cellR a (n+e) < P) : hmax (cellR a n) + 2*e ≤ hmax (cellR a (n+e)) := by
  obtain ⟨d,J,L,it⟩ := counted_itinerary (C := 2) (by decide) fa (by norm_num; exact a1) n
  have low : cellR a n < P :=
    ((Theorem6.edge_strict a).monotone (Nat.le_add_right n e)).trans_lt top
  have g := StoppedSync.cell_height_gain ih it e (cell_fus fa a1 n) low (cell_fus fa a1 (n+e)) top
  have : 2*e ≤ e*(L+2) := by nlinarith [Nat.zero_le (e*L)]
  omega

/-- The translate erasure at index zero costs at least
1 + 2(h(a)+1-ν(a)), for a successor as well. -/
theorem translate_gain {P a : ℚ} {e : ℕ} (ih : IH P) (fa : IsFusible a) (a1 : 1 ≤ a)
    (ga : LeastGrid a e) (ep : 0 < e) (top : cellR a 0 < P) :
    hmax (cellR a 0 - bit e) + 1 + 2*(hmax a+1-e) ≤ hmax (cellR a 0) := by
  have strict : 1 < a := lt_of_le_of_ne a1 fun eq => ga.2 0 ep (eq ▸ gOne 0)
  have lo : 1 ≤ a - bit e := by
    have cmp : 1 + bit e ≤ a := gStep (gOne _) ga.1 strict
    linarith
  have cap : e ≤ hmax a := le_of_not_gt fun lt => ga.2 _ lt (Splits.gridF fa le_rfl)
  obtain ⟨d,m,fa',w,dpos,mge,_⟩ := counted_cell_erasure fa (by linarith) 0 e ga.1
    (by omega) (fun _ => ga.2)
  have pr := CellTrace.price_below ih (cell_fus fa a1 0) top (w.lower (by linarith))
  have shift : cellR a 0 - bit e = cellR (a - bit e) 0 := by
    rw [show cellR a 0 = a+1 from Theorem6.edge_zero a,
      show cellR (a-bit e) 0 = a-bit e+1 from Theorem6.edge_zero _]
    ring
  have g := index_gain (n := 0) (e := m) ih fa' lo (by rw [Nat.zero_add]; exact pr.2.1)
  rw [Nat.zero_add] at g
  have hp := pr.2.2
  rw [shift]
  omega

/-- Different. -/
theorem different_proved : Different := by
  intro P F r a b N p q i k c
  rcases c.order.lt_or_eq with lt | same
  · exact lt
  exfalso
  subst same
  obtain ⟨fa, a1, wf⟩ := c.lf
  obtain ⟨pN, gx⟩ := lag_grid c.lf c.gf
  obtain ⟨qN, gy⟩ := lag_grid c.lr c.gr
  have time := c.time
  have pos := c.positive
  have first := c.first
  have ih := c.ih
  have xP : cellR a i < P := (trace_le wf.to_trace le_rfl).trans_lt c.fp
  have cap : ∀ e, LeastGrid a e → e ≤ hmax a :=
    fun e g => le_of_not_gt fun lt => g.2 _ lt (Splits.gridF fa le_rfl)
  cases i with
  | zero =>
    have ex := cap _ (translate_depth.mp gx)
    cases k with
    | zero => have := lg_unique gx gy; omega
    | succ k => have := lg_unique gy (positive_depth fa k); omega
  | succ i =>
    have hx : N-p = hmax a+1+i+1 := by have := lg_unique gx (positive_depth fa i); omega
    rw [hx, ReferenceBit.cell_width, add_sub_cancel_right] at first
    have below : ∀ m ≤ i, cellR a m < P := fun m h =>
      ((Theorem6.edge_strict a).monotone (by omega : m ≤ i+1)).trans_lt xP
    cases k with
    | zero =>
      have ga := translate_depth.mp gy
      have ex := cap _ ga
      have tg := translate_gain ih fa a1 ga (by omega) (below 0 (by omega))
      have ig := index_gain (n := 0) (e := i) ih fa a1 (by rw [Nat.zero_add]; exact below i le_rfl)
      rw [Nat.zero_add] at ig
      omega
    | succ k =>
      have hy : N-q = hmax a+1+k+1 := by have := lg_unique gy (positive_depth fa k); omega
      rw [hy, ReferenceBit.cell_width, add_sub_cancel_right] at first
      obtain ⟨e, rfl⟩ : ∃ e, i = k+e := ⟨i-k, by omega⟩
      have ig := index_gain (n := k) (e := e) ih fa a1 (below _ le_rfl)
      omega

/-! ## Low -/

/-- The low base (I,J) = 3/2 - b_(I+2) - b_(I+J+2) is S^J Z_I. -/
theorem low_iter (I J : ℕ) :
    Theorem6.S^[J] (PriceLaws.Zlow I) = 3/2 - bit (I+2) - bit (I+J+2) := by
  obtain ⟨fz, hz⟩ := PriceLaws.Zlow_data I
  rw [(PriceLaws.succ_iter fz J).2.2, hz, show I+2+J = I+J+2 by omega]
  unfold PriceLaws.Zlow
  have := bit_succ (I+1)
  rw [show I+1+1 = I+2 by omega] at this
  linarith

theorem low_one (I J : ℕ) : 1 ≤ (3/2 : ℚ) - bit (I+2) - bit (I+J+2) := by
  have e : bit 2 = 1/4 := by norm_num [Theorem6.bit]
  have h1 : bit (I+2) ≤ 1/4 := e ▸ bit_le (show 2 ≤ I+2 by omega)
  have h2 : bit (I+J+2) ≤ 1/4 := e ▸ bit_le (show 2 ≤ I+J+2 by omega)
  have h3 : (3/2 : ℚ) - 1/4 - 1/4 = 1 := by norm_num
  linarith

theorem low_data (I J : ℕ) : IsFusible ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) ∧
    hmax ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) = I+J+2 := by
  obtain ⟨fz, hz⟩ := PriceLaws.Zlow_data I
  obtain ⟨f, h, -⟩ := PriceLaws.succ_iter fz J
  rw [low_iter] at f h
  exact ⟨f, by omega⟩

/-- The low-stage price from PriceLaws' low row and runs:
h(𝒞(S^J Z_I, n)) = J + (I+2)(I+J+n+4) + 1 = (I+2)(n+J)+J+(I+3)². -/
theorem low_cell {P : ℚ} (ih : IH P) (I J n : ℕ)
    (lt : cellR ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) n < P) :
    hmax (cellR ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) n) = J + ((I+2)*(I+J+n+4)+1) := by
  obtain ⟨fz, hz⟩ := PriceLaws.Zlow_data I
  have z1 : 1 ≤ PriceLaws.Zlow I := by
    have := low_one I 0
    rw [← low_iter I 0] at this
    simpa using this
  obtain ⟨-, hb⟩ := low_data I J
  rw [PriceLaws.cellR_eq, hb, ← low_iter] at lt ⊢
  have run := PriceLaws.run_price ih fz z1 J (by rw [hz]; omega) lt
  have sle : Theorem6.S (PriceLaws.Zlow I) ≤ Theorem6.S (Theorem6.S^[J] (PriceLaws.Zlow I)) := by
    have e1 := (PriceLaws.succ_iter fz 1).2.2
    have eJ := (PriceLaws.succ_iter fz (J+1)).2.2
    rw [Function.iterate_succ_apply'] at eJ
    simp only [Function.iterate_one] at e1
    rw [e1, eJ]
    linarith [bit_le (show hmax (PriceLaws.Zlow I) + 1 ≤ hmax (PriceLaws.Zlow I) + (J+1) by omega)]
  have low := PriceLaws.low_price ih I (I+J+2+1+n) (by omega) (by linarith)
  rw [run, low]
  ring

theorem grid_three_halves (m : ℕ) (h : 1 ≤ m) : EnxLimit.Grid (3/2 : ℚ) m :=
  gUp ⟨3, by norm_num⟩ h

theorem grid_low (I J m : ℕ) (h : I+J+2 ≤ m) :
    EnxLimit.Grid ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) m :=
  gSub (gSub (grid_three_halves m (by omega)) (gUp (grid_bit _) (by omega))) (gUp (grid_bit _) h)

theorem least_low_succ (I J : ℕ) :
    LeastGrid ((3/2 : ℚ) - bit (I+2) - bit (I+(J+1)+2)) (I+J+3) := by
  refine ⟨grid_low I (J+1) _ (by omega), fun m lt g => ?_⟩
  have d := gSub (gUp g (show m ≤ I+J+2 by omega)) (grid_low I J (I+J+2) le_rfl)
  have e : (3/2 : ℚ) - bit (I+2) - bit (I+(J+1)+2) - (3/2 - bit (I+2) - bit (I+J+2)) =
      bit (I+J+2+1) := by
    rw [show I+(J+1)+2 = I+J+2+1 by omega, bit_succ (I+J+2)]; ring
  rw [e] at d
  exact Floor.not_grid_bit _ d

theorem least_low_zero (I : ℕ) :
    LeastGrid ((3/2 : ℚ) - bit (I+1+2) - bit (I+1+0+2)) (I+1+1) := by
  have eq : (3/2 : ℚ) - bit (I+1+2) - bit (I+1+0+2) = 3/2 - bit (I+1+1) := by
    rw [show I+1+0+2 = I+1+1+1 by omega, show I+1+2 = I+1+1+1 by omega, bit_succ (I+1+1)]; ring
  rw [eq]
  refine ⟨gSub (grid_three_halves _ (by omega)) (grid_bit _), fun m lt g => ?_⟩
  have d := gSub (grid_three_halves (I+1) (by omega)) (gUp g (show m ≤ I+1 by omega))
  rw [show (3/2 : ℚ) - (3/2 - bit (I+1+1)) = bit (I+1+1) by ring] at d
  exact Floor.not_grid_bit _ d

/-- The three last increments of (positive index I+2, translated successor I+3,
translated Z_I with I>0 2I+5), with the least depth G of the cell; the base-1 translate is 2. -/
theorem low_inc {P y : ℚ} (ih : IH P) {I J n G : ℕ} (hy : y = 3/2 - bit (I+2) - bit (I+J+2))
    (g : LeastGrid (cellR y n) G) (lt : cellR y n < P) :
    (0 < n ∧ G = I+J+3+n ∧ hmax (cellR y n - bit G) + (I+2) = hmax (cellR y n)) ∨
    (n = 0 ∧ 0 < J ∧ G = I+J+2 ∧ hmax (cellR y n - bit G) + (I+3) = hmax (cellR y n)) ∨
    (n = 0 ∧ J = 0 ∧ 0 < I ∧ G = I+1 ∧ hmax (cellR y n - bit G) + (2*I+5) = hmax (cellR y n)) ∨
    (n = 0 ∧ J = 0 ∧ I = 0 ∧ G = 0) := by
  obtain ⟨fb, hb⟩ := low_data I J
  rw [← hy] at fb hb
  have zero : cellR y 0 = y+1 := Theorem6.edge_zero y
  cases n with
  | succ m =>
    left
    have hG : G = hmax y + 1 + m + 1 := by have := lg_unique g (positive_depth fb m); omega
    have e : cellR y (m+1) - bit G = cellR y m := by
      rw [hG, ReferenceBit.cell_width, add_sub_cancel_right]
    have lt' : cellR y m < P := ((Theorem6.edge_strict y).monotone (Nat.le_succ m)).trans_lt lt
    have h1 := low_cell ih I J m (by rw [← hy]; exact lt')
    have h2 := low_cell ih I J (m+1) (by rw [← hy]; exact lt)
    rw [← hy] at h1 h2
    refine ⟨by omega, by omega, ?_⟩
    rw [e, h1, h2]
    ring
  | zero =>
    have ga := translate_depth.mp g
    cases J with
    | succ J =>
      right; left
      have hG : G = I+J+3 := by rw [hy] at ga; have := lg_unique ga (least_low_succ I J); omega
      have e : cellR y 0 - bit G = cellR ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) 0 := by
        rw [zero, show cellR ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) 0 =
            (3/2 : ℚ) - bit (I+2) - bit (I+J+2) + 1 from Theorem6.edge_zero _, hG, hy,
          show I+(J+1)+2 = I+J+2+1 by omega, show I+J+3 = I+J+2+1 by omega, bit_succ (I+J+2)]
        ring
      have lt' : cellR ((3/2 : ℚ) - bit (I+2) - bit (I+J+2)) 0 < P := by
        rw [← e]; linarith [bit_pos G]
      have h1 := low_cell ih I J 0 lt'
      have h2 := low_cell ih I (J+1) 0 (by rw [← hy]; exact lt)
      rw [← hy] at h2
      refine ⟨rfl, by omega, by omega, ?_⟩
      rw [e, h1, h2]
      ring
    | zero =>
      cases I with
      | succ I =>
        right; right; left
        have hG : G = I+2 := by rw [hy] at ga; have := lg_unique ga (least_low_zero I); omega
        have e : cellR y 0 - bit G = cellR ((3/2 : ℚ) - bit (I+2) - bit (I+0+2)) 0 := by
          rw [zero, show cellR ((3/2 : ℚ) - bit (I+2) - bit (I+0+2)) 0 =
              (3/2 : ℚ) - bit (I+2) - bit (I+0+2) + 1 from Theorem6.edge_zero _, hG, hy,
            show I+1+0+2 = I+2+1 by omega, show I+1+2 = I+2+1 by omega, show I+0+2 = I+2 by omega,
            bit_succ (I+2)]
          ring
        have lt' : cellR ((3/2 : ℚ) - bit (I+2) - bit (I+0+2)) 0 < P := by
          rw [← e]; linarith [bit_pos G]
        have h1 := low_cell ih I 0 0 lt'
        have h2 := low_cell ih (I+1) 0 0 (by rw [← hy]; exact lt)
        rw [← hy] at h2
        refine ⟨rfl, rfl, by omega, by omega, ?_⟩
        rw [e, h1, h2]
        ring
      | zero =>
        right; right; right
        have two : cellR y 0 = 2 := by
          rw [zero, hy]; norm_num [Theorem6.bit]
        rw [two] at g
        exact ⟨rfl, rfl, rfl, lg_unique g ⟨⟨2, by norm_num⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- Low bases are ordered by group, then by successor count. -/
theorem low_order {a b : ℚ} {I J I' J' : ℕ} (ha : a = 3/2 - bit (I+2) - bit (I+J+2))
    (hb : b = 3/2 - bit (I'+2) - bit (I'+J'+2)) (ab : a < b) : I < I' ∨ (I = I' ∧ J < J') := by
  by_contra! h
  rcases h.1.lt_or_eq with lt | eq
  · have h1 := bit_le (show I'+2 ≤ I+1 by omega)
    have h2 := bit_le (show I+2 ≤ I+J+2 by omega)
    have h3 := bit_succ (I+1)
    have h4 := bit_pos (I'+J'+2)
    rw [show I+1+1 = I+2 by omega] at h3
    linarith
  · subst eq
    have h2 := bit_le (show I'+J'+2 ≤ I'+J+2 by have := h.2 rfl; omega)
    linarith

/-- B < 3/2 contradicts the second inequality of (15). -/
theorem low_below {P F r a b : ℚ} {N p q i k : ℕ} (c : Comparison P F r a b N p q i k)
    (ab : a < b) (bl : b < 3/2) : False := by
  obtain ⟨fa, a1, wf⟩ := c.lf
  obtain ⟨fb, b1, wr⟩ := c.lr
  obtain ⟨pN, gx⟩ := lag_grid c.lf c.gf
  obtain ⟨qN, gy⟩ := lag_grid c.lr c.gr
  have xP : cellR a i < P := (trace_le wf.to_trace le_rfl).trans_lt c.fp
  have yP : cellR b k < P := (trace_le wr.to_trace le_rfl).trans_lt c.rp
  obtain ⟨I, J, ha⟩ := GainBounds.low_base_index ⟨a, fa, a1⟩ (show a < 3/2 by linarith)
  obtain ⟨I', J', hb⟩ := GainBounds.low_base_index ⟨b, fb, b1⟩ bl
  change a = _ at ha
  change b = _ at hb
  have second := c.second
  have time := c.time
  rcases low_order ha hb ab with _ | ⟨_, _⟩ <;>
  rcases low_inc c.ih ha gx xP with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
  rcases low_inc c.ih hb gy yP with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
  omega

/-- The sub-step left open: a target base
at or above 3/2 must pass 3/2 after its shift, and its stopped gain exceeds the allowed
price difference or violates the duration bound. -/
def LowCross : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → a < 3/2 → 3/2 ≤ b → False

/-- Low, under LowCross for the case b ≥ 3/2. -/
theorem low_proved (cross : LowCross) : Low := by
  intro P F r a b N p q i k c ab al
  rcases lt_or_ge b (3/2) with bl | bl
  · exact low_below c ab bl
  · exact cross c ab al bl

/-! ## High -/

/-- The walk content: either the y walk pays the source (first case,
payment (9): h(F) ≤ h(r)), or x' visits the first base z ≤ a' of the y' walk with index lead
d ≥ 1 at precision K ≥ 5 after s steps, with λ ≥ (K-2)(K-3)/2 marked limits,
arrival precision K+d ≥ j-1, e' ≥ 4, and the index gain (8)
h(x')-h(y') ≥ d(λ+2)-s. -/
def HighWalk : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → 7/4 ≤ a →
    hmax F ≤ hmax r ∨
    ∃ K d s l : ℕ, 5 ≤ K ∧ 1 ≤ d ∧ 4 ≤ N - q ∧ N - p ≤ K + d + 1 ∧
      2*s ≤ (K-5)*(K-2) ∧ (K-2)*(K-3) ≤ 2*l ∧
      hmax (cellR b k - bit (N-q)) + d*(l+2) ≤ hmax (cellR a i - bit (N-p)) + s

/-- High, under HighWalk: the count. -/
theorem high_proved (walk : HighWalk) : High := by
  intro P F r a b N p q i k c ab ha
  have fail := c.fail
  have first := c.first
  have time := c.time
  rcases walk c ab ha with pay | ⟨K, d, s, l, K5, d1, e4, jK, hs, hl, gain⟩
  · omega
  obtain ⟨K, rfl⟩ : ∃ K', K = K'+5 := ⟨K-5, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  rw [show K+5-5 = K by omega, show K+5-2 = K+3 by omega] at hs
  rw [show K+5-2 = K+3 by omega, show K+5-3 = K+2 by omega] at hl
  have qp : q ≤ p + K + d + 3 := by have := c.positive; omega
  nlinarith [Nat.zero_le (d*l)]

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends.different_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends.low_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends.high_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_comparisonends.low_below
