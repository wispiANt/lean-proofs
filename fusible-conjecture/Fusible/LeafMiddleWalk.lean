module

public import Fusible.LMiddle
public import Fusible.StrictChartGeometry
public import Fusible.ReferenceBit

@[expose] public section

/-! Leaf `MiddleWalk` of `LMiddle`.

For a comparison with 3/2 ≤ a < 7/4 this module proves the four-way disjunction of
`L_middle.MiddleWalk` outright when b < 7/4, and also when the y cell already has precision
at least j (payment (9) at y itself). The one hypothesis left, `EntryWalk`, is the case
7/4 ≤ b with y precision below j: `LeafEntryCross` proves this case in `entryWalk_closed`.

Below 7/4 the proof follows with exact prices in place of the estimates:
* `classify`: every occupied base in [3/2,7/4) is S^T B_{iJ} (the converse of
  `PriceLaws.block_bases`), by the digit law `Theorem6.level_one_height`.
* `drop`: x′ = x − b_j and y′ = y − b_{e′} (j, e′ least depths) in the four shapes positive
  index, translated successor, translated B_{iJ} (J>0), translated L_i, with the exact
  prices (16) of both cells (`PriceLaws.block_price_cell`).
* `assemble`: the split into Entry (y′ translated on L_m), one block
  (`SameBlock`, with the lift) and different blocks (`DiffBlock`: gate
  parameter K and approach s from H_{i+1}(z) = (z−2)² + H_i(2z) over several blocks). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_middlewalk
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
open Integration (Comparison)
open PriceLaws (gateH blockA blockB L blockBase gateH_succ)
open L_middle (Paid Entry SameBlock DiffBlock MiddleWalk MiddleR middle_proved)
noncomputable section

/-! ## Small facts -/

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

theorem lsb {x : ℚ} {a b : ℕ} (g : EnxLimit.Grid x a) (ab : a < b) :
    LeastGrid (x - bit b) b := by
  refine ⟨gSub (gUp g ab.le) (gPow _ _ le_rfl), ?_⟩
  intro j jb gj
  have grid := gSub (gUp g (show a ≤ b-1 by omega)) (gUp gj (show j ≤ b-1 by omega))
  have bitGrid : EnxLimit.Grid (bit b) (b-1) := by convert grid using 1; ring
  rw [← Nat.sub_add_cancel (show 1 ≤ b by omega)] at bitGrid
  exact Splits.not_grid_half _ bitGrid

theorem g74 (n : ℕ) (h : 2 ≤ n) : EnxLimit.Grid (7/4 : ℚ) n := gUp ⟨7, by norm_num⟩ h

theorem bit2 (n : ℕ) : bit n = 2 * bit (n+1) := by rw [bit_succ]; ring

theorem blockA_succ (i : ℕ) : blockA (i+1) = 4 * blockA i + 1 := rfl

theorem blockB_succ (i : ℕ) : blockB (i+1) = 2 * blockB i - 4 := by
  show (4:ℤ) - 2^(i+1+1) = 2 * (4 - 2^(i+1)) - 4
  ring

theorem blockA_one (i : ℕ) : (1:ℤ) ≤ blockA i := by
  have := L_middle.blockA_ge i
  have : (0:ℤ) ≤ i := by positivity
  nlinarith [sq_nonneg (i:ℤ)]

/-! ## Block bases -/

/-- Closed form of S^T B_{iJ}. -/
theorem base_val (i J T : ℕ) : Theorem6.S^[T] (blockBase i J) =
    7/4 - bit (i+3) - bit (i+J+3) + bit (i+J+4) - bit (i+J+4+T) := by
  obtain ⟨f, h⟩ := PriceLaws.blockBase_data i J
  rw [(PriceLaws.succ_iter f T).2.2, h]
  unfold blockBase L
  rw [show i + 1 + 2 = i + 3 by omega]

theorem L_mono {m n : ℕ} (h : m ≤ n) : L m ≤ L n := by
  unfold L; linarith [bit_le (show m + 2 ≤ n + 2 by omega)]

/-- Bases are ordered by block, then by J, then by T. -/
theorem order {i J T i' J' T' : ℕ}
    (lt : Theorem6.S^[T] (blockBase i J) < Theorem6.S^[T'] (blockBase i' J')) :
    i < i' ∨ (i = i' ∧ (J < J' ∨ (J = J' ∧ T < T'))) := by
  rcases lt_trichotomy i i' with h | h | h
  · exact .inl h
  · subst h
    right; refine ⟨rfl, ?_⟩
    rw [base_val, base_val] at lt
    rcases lt_trichotomy J J' with h | h | h
    · exact .inl h
    · subst h
      right; refine ⟨rfl, ?_⟩
      by_contra! le
      linarith [bit_le (show i + J + 4 + T' ≤ i + J + 4 + T by omega)]
    · exfalso
      have e1 := bit2 (i + J' + 3)
      have e2 := bit_le (show i + J' + 4 ≤ i + J + 3 by omega)
      have e3 := bit_le (show i + J + 4 ≤ i + J + 4 + T by omega)
      have e4 := bit_pos (i + J' + 4 + T')
      rw [show i + J' + 3 + 1 = i + J' + 4 by omega] at e1
      linarith
  · exfalso
    have h1 := (PriceLaws.block_bases i' J' T').2.2.2
    have h2 := (PriceLaws.block_bases i J T).2.2.1
    have h3 := L_mono (show i' + 1 ≤ i by omega)
    linarith

/-- Every occupied base in [3/2,7/4) is S^T B_{iJ}. -/
theorem classify {a : ℚ} (fa : IsFusible a) (lo : 3/2 ≤ a) (hi : a < 7/4) :
    ∃ i J T : ℕ, a = Theorem6.S^[T] (blockBase i J) := by
  have g2 : EnxLimit.Grid (2:ℚ) (hmax a) := by
    simpa only [one_add_one_eq_two] using gAdd (gOne (hmax a)) (gOne (hmax a))
  have gd : EnxLimit.Grid (2 - a) (0 + hmax a) := by
    rw [Nat.zero_add]; exact gSub g2 (Splits.gridF fa le_rfl)
  have lt1 : 2 - a < bit 0 := by norm_num [bit]; linarith
  obtain ⟨w, ord, val, bnd⟩ := Theorem6.digits_of_grid (hmax a) 0 (2 - a) gd (by linarith) lt1
  have pt : Theorem6.Point 1 w = a := by
    unfold Theorem6.Point; rw [val]; push_cast; ring
  have b1 : bit 1 = 1/2 := by norm_num [bit]
  have b2 : bit 2 = 1/4 := by norm_num [bit]
  have b3 : bit 3 = 1/8 := by norm_num [bit]
  rcases w with _ | ⟨h, r⟩
  · simp [Theorem6.value] at val; linarith
  obtain ⟨hb1, hb2⟩ := Theorem6.head_bounds ord
  rw [val] at hb1 hb2
  have hpos := (bnd h (by simp)).1
  have dig : Theorem6.Digits (h :: r) := ⟨ord, fun x hx => (bnd x hx).1⟩
  have len := (Theorem6.level_one_height dig).1.mp (by rw [pt]; exact fa)
  have ord' : List.Pairwise (· < ·) (h :: r) := ord
  rcases (show h = 1 ∨ h = 2 ∨ 3 ≤ h by omega) with h1 | h1 | h3
  · subst h1
    refine ⟨0, 0, 0, ?_⟩
    simp only [Function.iterate_zero, id_eq, PriceLaws.blockBase_zero, PriceLaws.L_zero]
    rw [b1] at hb1
    linarith
  · subst h1
    simp only [Theorem6.value, List.map, List.sum_cons] at val
    rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w₄, r4⟩⟩⟩⟩
    · simp only [List.map, List.sum_nil, add_zero] at val; rw [b2] at val; linarith
    · have hx : 2 < x := List.rel_of_pairwise_cons ord' (by simp)
      refine ⟨x - 2, 0, 0, ?_⟩
      rw [base_val]
      simp only [Nat.add_zero]
      rw [show x - 2 + 3 = x + 1 by omega]
      have e := bit2 x
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at val; rw [b2] at val
      linarith
    · have hx : 2 < x := List.rel_of_pairwise_cons ord' (by simp)
      have hxy : x < y := List.rel_of_pairwise_cons ord'.of_cons (by simp)
      refine ⟨x - 3, y - x, 0, ?_⟩
      rw [base_val]
      simp only [Nat.add_zero]
      rw [show x - 3 + 3 = x by omega, show x - 3 + (y - x) + 3 = y by omega]
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at val; rw [b2] at val
      linarith
    · have hx : 2 < x := List.rel_of_pairwise_cons ord' (by simp)
      have hxy : x < y := List.rel_of_pairwise_cons ord'.of_cons (by simp)
      have hyz : y < z := List.rel_of_pairwise_cons ord'.of_cons.of_cons (by simp)
      refine ⟨x - 3, y - x - 1, z - y, ?_⟩
      have e := bit2 (x - 3 + (y - x - 1) + 3)
      rw [show x - 3 + (y - x - 1) + 3 + 1 = y by omega] at e
      rw [base_val, show x - 3 + 3 = x by omega, show x - 3 + (y - x - 1) + 4 = y by omega,
        show y + (z - y) = z by omega]
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at val; rw [b2] at val
      linarith
    · simp at len; omega
  · have := bit_le h3
    rw [b3] at this
    linarith

/-! ## Least depths and drops of the block bases -/

theorem depth_succ (i J t : ℕ) :
    LeastGrid (Theorem6.S^[t+1] (blockBase i J)) (i+J+t+5) := by
  have e : Theorem6.S^[t+1] (blockBase i J) =
      (7/4 - bit (i+3) - bit (i+J+3) + bit (i+J+4)) - bit (i+J+t+5) := by
    rw [base_val, show i+J+4+(t+1) = i+J+t+5 by omega]
  rw [e]
  exact lsb (a := i+J+t+4) (gAdd (gSub (gSub (g74 _ (by omega)) (gPow _ _ (by omega)))
    (gPow _ _ (by omega))) (gPow _ _ (by omega))) (by omega)

theorem depth_J (i J0 : ℕ) :
    LeastGrid (Theorem6.S^[0] (blockBase i (J0+1))) (i+J0+4) := by
  have e : Theorem6.S^[0] (blockBase i (J0+1)) = (7/4 - bit (i+3)) - bit (i+J0+4) := by
    rw [base_val]
    simp only [Nat.add_zero]
    rw [show i+(J0+1)+3 = i+J0+4 by omega]
    ring
  rw [e]
  exact lsb (a := i+3) (gSub (g74 _ (by omega)) (gPow _ _ le_rfl)) (by omega)

theorem depth_L (i0 : ℕ) : LeastGrid (Theorem6.S^[0] (blockBase (i0+1) 0)) (i0+3) := by
  have e : Theorem6.S^[0] (blockBase (i0+1) 0) = 7/4 - bit (i0+3) := by
    rw [base_val]
    simp only [Nat.add_zero]
    rw [show i0+1+3 = i0+3+1 by omega]
    have := bit2 (i0+3)
    linarith
  rw [e]
  exact lsb (a := 2) (g74 2 le_rfl) (by omega)

theorem grid_L (i : ℕ) : EnxLimit.Grid (Theorem6.S^[0] (blockBase i 0)) (i+2) := by
  have e : Theorem6.S^[0] (blockBase i 0) = 7/4 - bit (i+2) := by
    rw [base_val]
    simp only [Nat.add_zero]
    rw [show i+3 = i+2+1 by omega]
    have := bit2 (i+2)
    linarith
  rw [e]
  exact gSub (g74 _ (by omega)) (gPow _ _ le_rfl)

theorem drop_succ (i J t : ℕ) : Theorem6.S^[t+1] (blockBase i J) - bit (i+J+t+5) =
    Theorem6.S^[t] (blockBase i J) := by
  rw [base_val, base_val, show i+J+4+(t+1) = i+J+4+t+1 by omega,
    show i+J+t+5 = i+J+4+t+1 by omega]
  have := bit2 (i+J+4+t)
  linarith

theorem drop_J (i J0 : ℕ) : Theorem6.S^[0] (blockBase i (J0+1)) - bit (i+J0+4) =
    Theorem6.S^[0] (blockBase i J0) := by
  rw [base_val, base_val]
  simp only [Nat.add_zero]
  rw [show i+(J0+1)+3 = i+J0+3+1 by omega, show i+J0+4 = i+J0+3+1 by omega]
  have := bit2 (i+J0+3)
  linarith

theorem drop_L (i0 : ℕ) : Theorem6.S^[0] (blockBase (i0+1) 0) - bit (i0+3) =
    Theorem6.S^[0] (blockBase i0 0) := by
  rw [base_val, base_val]
  simp only [Nat.add_zero]
  rw [show i0+1+3 = i0+3+1 by omega]
  have := bit2 (i0+3)
  linarith

/-! ## Prices -/

/-- (16) in cell form: the price of 𝒞(S^T B_{iJ}, n), with P₁ = 2J+T+6+n. -/
def price (i J T n : ℕ) : ℤ :=
  gateH i (2 * J + T + 6 + n) + J * ((2 * J + T + 6 + n : ℤ) - J - 4) + T

theorem price_cell {P : ℚ} (ih : IH P) (i J T n : ℕ)
    (lt : cellR (Theorem6.S^[T] (blockBase i J)) n < P) :
    (hmax (cellR (Theorem6.S^[T] (blockBase i J)) n) : ℤ) = price i J T n :=
  PriceLaws.block_price_cell ih i J T n lt

theorem price_L (m : ℕ) : price m 0 0 0 = gateH m 6 := by unfold price; norm_num

/-- The four shapes of a cell z over S^T B_{iJ} and of its drop z − b_G at its least depth G,
with both prices. -/
def DCases (hz' hz : ℤ) (G i J T n : ℕ) : Prop :=
  (∃ m, n = m+1 ∧ G = i+J+T+m+6 ∧ hz' = price i J T m ∧ hz = price i J T (m+1)) ∨
  (∃ t, n = 0 ∧ T = t+1 ∧ G = i+J+t+5 ∧ hz' = price i J t 0 ∧ hz = price i J (t+1) 0) ∨
  (∃ J0, n = 0 ∧ T = 0 ∧ J = J0+1 ∧ G = i+J0+4 ∧ hz' = price i J0 0 0 ∧
    hz = price i (J0+1) 0 0) ∨
  (n = 0 ∧ T = 0 ∧ J = 0 ∧ G ≤ i+2 ∧ ∀ i0, i = i0+1 →
    G = i0+3 ∧ hz' = price i0 0 0 0 ∧ hz = price (i0+1) 0 0 0)

theorem drop {P : ℚ} (ih : IH P) (i J T n G : ℕ) {z : ℚ}
    (hz : z = cellR (Theorem6.S^[T] (blockBase i J)) n) (g : LeastGrid z G) (lt : z < P) :
    DCases (hmax (z - bit G)) (hmax z) G i J T n := by
  obtain ⟨fc, hc, -, -⟩ := PriceLaws.block_bases i J T
  subst hz
  cases n with
  | succ m =>
    left
    have hG : G = hmax (Theorem6.S^[T] (blockBase i J)) + 1 + m + 1 := by
      have := lg_unique g (StrictCharts.positive_depth fc m); omega
    have e : cellR (Theorem6.S^[T] (blockBase i J)) (m+1) - bit G =
        cellR (Theorem6.S^[T] (blockBase i J)) m := by
      rw [hG, ReferenceBit.cell_width]; ring
    have lt' : cellR (Theorem6.S^[T] (blockBase i J)) m < P := by
      rw [← e]; linarith [bit_pos G]
    refine ⟨m, rfl, by omega, ?_, price_cell ih i J T (m+1) lt⟩
    rw [e]; exact price_cell ih i J T m lt'
  | zero =>
    have ga := StrictCharts.translate_depth.mp g
    have shift : ∀ c : ℚ, cellR c 0 = c + 1 := fun c => Theorem6.edge_zero c
    have e0 : cellR (Theorem6.S^[T] (blockBase i J)) 0 - bit G =
        cellR (Theorem6.S^[T] (blockBase i J) - bit G) 0 := by
      rw [shift, shift]; ring
    have lt' : cellR (Theorem6.S^[T] (blockBase i J) - bit G) 0 < P := by
      rw [← e0]; linarith [bit_pos G]
    rw [e0]
    cases T with
    | succ t =>
      right; left
      have hG := lg_unique ga (depth_succ i J t)
      subst hG
      rw [drop_succ] at lt' ⊢
      exact ⟨t, rfl, rfl, rfl, price_cell ih i J t 0 lt', price_cell ih i J (t+1) 0 lt⟩
    | zero =>
      cases J with
      | succ J0 =>
        right; right; left
        have hG := lg_unique ga (depth_J i J0)
        subst hG
        rw [drop_J] at lt' ⊢
        exact ⟨J0, rfl, rfl, rfl, rfl, price_cell ih i J0 0 0 lt', price_cell ih i (J0+1) 0 0 lt⟩
      | zero =>
        right; right; right
        refine ⟨rfl, rfl, rfl, le_of_not_gt fun h => ga.2 _ h (grid_L i), ?_⟩
        intro i0 hi
        subst hi
        have hG := lg_unique ga (depth_L i0)
        subst hG
        rw [drop_L] at lt' ⊢
        exact ⟨rfl, price_cell ih i0 0 0 0 lt', price_cell ih (i0+1) 0 0 0 lt⟩

/-! ## The gate recurrence over several blocks -/

theorem gate_mono (α : ℕ) {z w : ℤ} (hz : 1 ≤ z) (hw : z ≤ w) : gateH α z ≤ gateH α w := by
  have A1 := blockA_one α
  have B1 := L_middle.blockB_ge α
  have m1 : 0 ≤ blockA α * (w + z - 2) := mul_nonneg (by linarith) (by linarith)
  have m2 : 0 ≤ (w - z) * (blockA α * (w + z) + blockB α) :=
    mul_nonneg (by linarith) (by linarith)
  unfold gateH
  nlinarith

/-- H_{α+d}(Q) − H_α(2^d Q) is a sum of d squares, at most (4^d−1)Q²/3. -/
theorem rec_split (α d : ℕ) (Q : ℤ) (hQ : 1 ≤ Q) :
    0 ≤ gateH (α+d) Q - gateH α (2^d * Q) ∧
      3 * (gateH (α+d) Q - gateH α (2^d * Q)) ≤ (4^d - 1) * Q^2 := by
  induction d generalizing Q with
  | zero => simp
  | succ d ih =>
    obtain ⟨h0, h3⟩ := ih (2*Q) (by omega)
    have e : gateH (α + (d+1)) Q = (Q-2)^2 + gateH (α+d) (2*Q) := by
      rw [show α + (d+1) = (α+d)+1 by omega, gateH_succ]
    have e2 : (2:ℤ)^(d+1) * Q = 2^d * (2*Q) := by ring
    have e3 : (4:ℤ)^(d+1) = 4 * 4^d := by ring
    rw [e, e2, e3]
    constructor
    · nlinarith [sq_nonneg (Q-2)]
    · nlinarith [sq_nonneg (Q-2)]

/-- One more unit of parameter in block α+d gains at least 2^d units in block α. -/
theorem rec_inc (α d : ℕ) (Q : ℤ) (hQ : 2 ≤ Q) :
    gateH α (2^d * Q + 2^d) - gateH α (2^d * Q) ≤ gateH (α+d) (Q+1) - gateH (α+d) Q := by
  induction d generalizing Q with
  | zero => simp
  | succ d ih =>
    have a1 := ih (2*Q+1) (by omega)
    have a0 := ih (2*Q) (by omega)
    have e : ∀ z, gateH (α + (d+1)) z = (z-2)^2 + gateH (α+d) (2*z) := fun z => by
      rw [show α + (d+1) = (α+d)+1 by omega, gateH_succ]
    rw [e, e]
    have r1 : (2:ℤ)^(d+1) * Q + 2^(d+1) = 2^d * (2*Q+1) + 2^d := by ring
    have r2 : (2:ℤ)^(d+1) * Q = 2^d * (2*Q) := by ring
    have r3 : (2:ℤ)^d * (2*Q) + 2^d = 2^d * (2*Q+1) := by ring
    have r4 : 2 * (Q+1) = 2*Q+1+1 := by ring
    rw [r1, r2, r4]
    rw [r3] at a0
    nlinarith [a0, a1]

/-! ## Profiles of x′ and y′ and the three branches -/

/-- The x side as SameBlock/DiffBlock use it: block α, x′ (or its lift) = 𝒞(S^Tx B_{α,Jx}, nx). -/
def XProf (hx' hx : ℤ) (j : ℕ) (α Jx Tx nx : ℕ) (δ lift : ℤ) : Prop :=
  (δ = 0 ∨ δ = 1) ∧ (lift = 0 ∨ lift = 1) ∧ hx' + lift = price α Jx Tx nx ∧
  hx - hx' = 2 * blockA α * (2 * Jx + Tx + 6 + nx : ℤ) + blockA α + blockB α + Jx + δ ∧
  (δ = 0 → (j : ℤ) + Jx = (2 * Jx + Tx + 6 + nx : ℤ) + α) ∧
  (δ = 1 → (j : ℤ) = α + Jx + 5 + Tx)

/-- The y side: y′ = 𝒞(S^Ty B_{β,Jy}, ny) with its exact price; y gains at least the
one-index increment; the depth bound T₁ ≤ e′−β−2. -/
def YProf (hy' hy : ℤ) (e : ℕ) (β Jy Ty ny : ℕ) : Prop :=
  hy' = price β Jy Ty ny ∧
  2 * blockA β * (2 * Jy + Ty + 6 + ny : ℤ) + blockA β + blockB β + Jy ≤ hy - hy' ∧
  (Ty : ℤ) + β + 2 ≤ e

/-- Y gains strictly more than the one-index increment (the tie lead). -/
def Strict (hy' hy : ℤ) (β Jy Ty ny : ℕ) : Prop :=
  2 * blockA β * (2 * Jy + Ty + 6 + ny : ℤ) + blockA β + blockB β + Jy + 1 ≤ hy - hy'

theorem same_of {hx' hx hy' hy : ℤ} {j e α Jx Tx nx Jy Ty ny : ℕ} {δ lift : ℤ}
    (X : XProf hx' hx j α Jx Tx nx δ lift) (Y : YProf hy' hy e α Jy Ty ny) (JJ : Jx ≤ Jy)
    (tie : δ = 1 → Jy = Jx → Strict hy' hy α Jy Ty ny) :
    SameBlock hx' hx hy' hy j e := by
  obtain ⟨d01, l01, px, ix, j0, j1⟩ := X
  obtain ⟨py, iy, dep⟩ := Y
  exact ⟨α, Jx, Tx, Jy, Ty, 2 * Jx + Tx + 6 + nx, 2 * Jy + Ty + 6 + ny, δ, lift, d01, l01,
    px, ix, py, iy, tie, JJ, dep, by omega, fun h => (j0 h).le, j1⟩

theorem entry_of {hx' hy' : ℤ} {j : ℕ} (m : ℕ) (P1 : ℤ) (h7 : 7 ≤ P1)
    (hx : gateH m P1 ≤ hx') (hy : hy' = price m 0 0 0) (hj : (j : ℤ) ≤ P1 + m + 2) :
    Entry hx' hy' j := by
  refine ⟨m, 0, P1, h7, by simp only [Nat.cast_zero, mul_zero]; positivity, hx, ?_, hj⟩
  rw [hy, price_L]; push_cast; linarith

/-- The approach bound 2s ≤ K² in the abstract: s = V + J(Q−J−4) + T with
3V ≤ (X−1)Q², Q ≥ 2J+T+6, and K² ≥ W² = XQ². -/
theorem two_s_bound (V J T Q X K W : ℤ) (h1 : 3 * V ≤ (X - 1) * Q^2) (hJ : 0 ≤ J)
    (hQJ : 2 * J + T + 6 ≤ Q) (hT : 0 ≤ T) (hXQ : Q^2 ≤ X * Q^2) (hW : W^2 = X * Q^2)
    (hK : W^2 ≤ K^2) : 2 * (V + J * (Q - J - 4) + T) ≤ K^2 := by
  have JQ : 4 * (J * (Q - J - 4)) ≤ (Q - 4)^2 := by nlinarith [sq_nonneg (Q - 4 - 2 * J)]
  nlinarith [sq_nonneg (Q - 6)]

set_option maxHeartbeats 1000000 in
theorem diff_of {hx' hx hy' hy : ℤ} {j e α Jx Tx nx β Jy Ty ny : ℕ} {δ lift : ℤ}
    (X : XProf hx' hx j α Jx Tx nx δ lift) (Y : YProf hy' hy e β Jy Ty ny) (lt : α < β) :
    DiffBlock hx' hx hy' hy j := by
  obtain ⟨d01, l01, px, ix, j0, j1⟩ := X
  obtain ⟨py, iy, -⟩ := Y
  obtain ⟨d, rfl⟩ : ∃ d, β = α + 1 + d := ⟨β - α - 1, by omega⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = α + 2^d * (2 * Jy + Ty + 6 + ny) := ⟨_, rfl⟩
  have K6 : α + 6 ≤ K := by
    have p1 : 0 < 2^d := Nat.two_pow_pos d
    have : 6 ≤ 2^d * (2 * Jy + Ty + 6 + ny) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ p1)
    omega
  have Q6 : (6:ℤ) ≤ 2 * Jy + Ty + 6 + ny := by omega
  obtain ⟨V0, V3⟩ := rec_split (α+1) d (2 * Jy + Ty + 6 + ny) (by omega)
  have gs := gateH_succ α (2^d * (2 * Jy + Ty + 6 + ny))
  have inc := rec_inc α (d+1) (2 * Jy + Ty + 6 + ny) (by omega)
  rw [show α + (d+1) = α + 1 + d by omega] at inc
  have pw0 : (1:ℤ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have pw : (2:ℤ) ≤ 2^(d+1) := by rw [pow_succ]; linarith
  have Qnn : (0:ℤ) ≤ 2^(d+1) * (2 * Jy + Ty + 6 + ny) := by positivity
  have mono := gate_mono α (z := 2^(d+1) * (2 * Jy + Ty + 6 + ny) + 2)
    (w := 2^(d+1) * (2 * Jy + Ty + 6 + ny) + 2^(d+1)) (by linarith) (by linarith)
  set Q : ℤ := 2 * Jy + Ty + 6 + ny with hQ
  set V : ℤ := gateH (α + 1 + d) Q - gateH (α + 1) (2^d * Q) with hV
  have hK : (K : ℤ) - α = 2^d * Q := by rw [hKdef, hQ]; push_cast; ring
  have JT : 0 ≤ (Jy : ℤ) * (Q - Jy - 4) := mul_nonneg (by positivity) (by omega)
  have Tnn : (0:ℤ) ≤ Ty := by positivity
  have s0 : 0 ≤ V + Jy * (Q - Jy - 4) + Ty := by linarith
  refine ⟨α, Jx, Tx, K, (V + Jy * (Q - Jy - 4) + Ty).toNat, 2 * Jx + Tx + 6 + nx, δ, lift,
    d01, l01, K6, px, ix, by omega, ?_, ?_, ?_, ?_⟩
  · rcases d01 with rfl | rfl
    · have := j0 rfl; omega
    · have := j1 rfl; omega
  · rw [Int.toNat_of_nonneg s0, py]
    have k1 : ((K : ℤ) - α - 2)^2 = (2^d * Q - 2)^2 := by
      rw [show (K : ℤ) - α - 2 = ((K : ℤ) - α) - 2 by ring, hK]
    have k2 : gateH α (2 * ((K : ℤ) - α)) = gateH α (2 * (2^d * Q)) := by rw [hK]
    rw [k1, k2]
    unfold price
    rw [← hQ]
    linarith
  · rw [Int.toNat_of_nonneg s0]
    have KQ : (K : ℤ) = α + 2^d * Q := by linarith
    have h4 : (4:ℤ)^d = 2^d * 2^d := by rw [← mul_pow]; norm_num
    have hX : ((2:ℤ)^d * Q)^2 = 4^d * Q^2 := by rw [h4]; ring
    have WQ : (0:ℤ) ≤ 2^d * Q := by positivity
    have big : (2^d * Q)^2 ≤ (K : ℤ)^2 := by
      rw [KQ]
      exact pow_le_pow_left₀ WQ (by linarith [(by positivity : (0:ℤ) ≤ α)]) 2
    have X1 : (1:ℤ) ≤ 4^d := one_le_pow₀ (by norm_num)
    have XQ : Q^2 ≤ 4^d * Q^2 := by simpa using mul_le_mul_of_nonneg_right X1 (sq_nonneg Q)
    exact two_s_bound V Jy Ty Q (4^d) K (2^d * Q) V3 (by positivity) (by omega) Tnn XQ hX big
  · have expand : gateH (α + 1 + d) (Q + 1) - gateH (α + 1 + d) Q =
        2 * blockA (α + 1 + d) * Q + blockA (α + 1 + d) + blockB (α + 1 + d) := by
      unfold gateH; ring
    have Jnn : (0:ℤ) ≤ Jy := by positivity
    rw [hK, show 2 * (2^d * Q) = 2^(d+1) * Q by ring]
    linarith

/-! ## Profiles of the concrete cells -/

theorem x1_prof {hx' hx : ℤ} {j : ℕ} (i J T m : ℕ) (hj : j = i+J+T+m+6)
    (h' : hx' = price i J T m) (h : hx = price i J T (m+1)) : XProf hx' hx j i J T m 0 0 := by
  subst h' h hj
  refine ⟨.inl rfl, .inl rfl, by ring, ?_, fun _ => by push_cast; ring, fun h => by norm_num at h⟩
  unfold price gateH; push_cast; ring

theorem x2_prof {hx' hx : ℤ} {j : ℕ} (i J t : ℕ) (hj : j = i+J+t+5)
    (h' : hx' = price i J t 0) (h : hx = price i J (t+1) 0) : XProf hx' hx j i J t 0 1 0 := by
  subst h' h hj
  refine ⟨.inr rfl, .inl rfl, by ring, ?_, fun h => by norm_num at h, fun _ => by push_cast; ring⟩
  unfold price gateH; push_cast; ring

/-- The lift: x′ translated on B_{i,u+3} costs one less than the pure cell of
index u on L_{i+1}, and x′ to x is that cell's one-index increment. -/
theorem x3_lift {hx' hx : ℤ} {j : ℕ} (i u : ℕ) (hj : j = i+u+7)
    (h' : hx' = price i (u+3) 0 0) (h : hx = price i (u+3+1) 0 0) :
    XProf hx' hx j (i+1) 0 0 u 0 1 := by
  subst h' h hj
  refine ⟨.inl rfl, .inr rfl, ?_, ?_, fun _ => by push_cast; ring, fun h => by norm_num at h⟩
  · simp only [price, gateH, blockA_succ, blockB_succ]; push_cast; ring
  · simp only [price, gateH, blockA_succ, blockB_succ]; push_cast; ring

theorem y1_prof {hy' hy : ℤ} {e : ℕ} (i J T m : ℕ) (he : e = i+J+T+m+6)
    (h' : hy' = price i J T m) (h : hy = price i J T (m+1)) : YProf hy' hy e i J T m := by
  subst h' h he
  refine ⟨rfl, le_of_eq ?_, by push_cast; omega⟩
  unfold price gateH; push_cast; ring

theorem y2_prof {hy' hy : ℤ} {e : ℕ} (i J t : ℕ) (he : e = i+J+t+5)
    (h' : hy' = price i J t 0) (h : hy = price i J (t+1) 0) :
    YProf hy' hy e i J t 0 ∧ Strict hy' hy i J t 0 := by
  subst h' h he
  have key : price i J (t+1) 0 - price i J t 0 =
      2 * blockA i * (2 * J + t + 6 + 0 : ℤ) + blockA i + blockB i + J + 1 := by
    unfold price gateH; push_cast; ring
  refine ⟨⟨rfl, by push_cast at key ⊢; linarith, by push_cast; omega⟩, ?_⟩
  unfold Strict; push_cast at key ⊢; linarith

theorem y3_prof {hy' hy : ℤ} {e : ℕ} (i J0 : ℕ) (he : e = i+J0+4)
    (h' : hy' = price i J0 0 0) (h : hy = price i (J0+1) 0 0) :
    YProf hy' hy e i J0 0 0 ∧ Strict hy' hy i J0 0 0 := by
  subst h' h he
  have A1 := blockA_one i
  have B1 := L_middle.blockB_ge i
  have AJ : 0 ≤ blockA i * (J0 : ℤ) := mul_nonneg (by linarith) (by positivity)
  have key : price i (J0+1) 0 0 - price i J0 0 0 =
      blockA i * (8 * J0 + 28) + 2 * blockB i + 2 * J0 + 3 := by
    unfold price gateH; push_cast; ring
  have Jnn : (0:ℤ) ≤ J0 := by positivity
  refine ⟨⟨rfl, ?_, by push_cast; omega⟩, ?_⟩
  · push_cast; nlinarith
  · unfold Strict; push_cast; nlinarith

theorem y4_prof {hy' hy : ℤ} {e : ℕ} (i0 : ℕ) (he : e = i0+3)
    (h' : hy' = price i0 0 0 0) (h : hy = price (i0+1) 0 0 0) :
    YProf hy' hy e i0 0 0 0 ∧ Strict hy' hy i0 0 0 0 := by
  subst h' h he
  have A1 := blockA_one i0
  have B1 := L_middle.blockB_ge i0
  have key : price (i0+1) 0 0 0 - price i0 0 0 0 = 108 * blockA i0 + 6 * blockB i0 + 16 := by
    simp only [price, gateH, blockA_succ, blockB_succ]; push_cast; ring
  refine ⟨⟨rfl, ?_, by push_cast; omega⟩, ?_⟩
  · push_cast; linarith
  · unfold Strict; push_cast; linarith

/-- Where y′ sits relative to the base of y (block i₂, row J₂, run T₂, index k). -/
def YInfo (hy' hy : ℤ) (i₂ J₂ T₂ k β Jy Ty ny : ℕ) : Prop :=
  (β = i₂ ∧ Jy = J₂ ∧ (Strict hy' hy β Jy Ty ny ∨ 1 ≤ k)) ∨
  (β = i₂ ∧ Jy + 1 = J₂ ∧ T₂ = 0 ∧ Strict hy' hy β Jy Ty ny) ∨
  (β + 1 = i₂ ∧ J₂ = 0 ∧ T₂ = 0 ∧ Jy = 0 ∧ Ty = 0 ∧ ny = 0 ∧ Strict hy' hy β Jy Ty ny)

theorem y_data {hy' hy : ℤ} {e i₂ J₂ T₂ k : ℕ} (Y : DCases hy' hy e i₂ J₂ T₂ k)
    (i2pos : J₂ = 0 → T₂ = 0 → k = 0 → 0 < i₂) :
    ∃ β Jy Ty ny, YProf hy' hy e β Jy Ty ny ∧ YInfo hy' hy i₂ J₂ T₂ k β Jy Ty ny := by
  rcases Y with ⟨m, rfl, he, h', h⟩ | ⟨t, rfl, rfl, he, h', h⟩ |
    ⟨J0, rfl, rfl, rfl, he, h', h⟩ | ⟨rfl, rfl, rfl, -, h4⟩
  · exact ⟨i₂, J₂, T₂, m, y1_prof i₂ J₂ T₂ m he h' h, .inl ⟨rfl, rfl, .inr (by omega)⟩⟩
  · obtain ⟨P, S⟩ := y2_prof i₂ J₂ t he h' h
    exact ⟨i₂, J₂, t, 0, P, .inl ⟨rfl, rfl, .inl S⟩⟩
  · obtain ⟨P, S⟩ := y3_prof i₂ J0 he h' h
    exact ⟨i₂, J0, 0, 0, P, .inr (.inl ⟨rfl, rfl, rfl, S⟩)⟩
  · obtain ⟨i0, rfl⟩ : ∃ i0, i₂ = i0 + 1 := ⟨i₂ - 1, by have := i2pos rfl rfl rfl; omega⟩
    obtain ⟨he, h', h⟩ := h4 i0 rfl
    obtain ⟨P, S⟩ := y4_prof i0 he h' h
    exact ⟨i0, 0, 0, 0, P, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, S⟩)⟩

/-- x positive-index or translated successor: x′ stays in the block and row of a. -/
theorem finish_plain {hx' hx hy' hy : ℤ} {i₁ J₁ T₁ i₂ J₂ T₂ k j e Tx nx β Jy Ty ny : ℕ}
    {δ : ℤ} (XP : XProf hx' hx j i₁ J₁ Tx nx δ 0) (hδ : δ = 1 → j ≤ i₁ + J₁ + T₁ + 4)
    (ord : i₁ < i₂ ∨ (i₁ = i₂ ∧ (J₁ < J₂ ∨ (J₁ = J₂ ∧ T₁ < T₂))))
    (pay : i₂ + J₂ + 4 + T₂ + 1 + k < j)
    (YP : YProf hy' hy e β Jy Ty ny) (info : YInfo hy' hy i₂ J₂ T₂ k β Jy Ty ny) :
    Entry hx' hy' j ∨ SameBlock hx' hx hy' hy j e ∨ DiffBlock hx' hx hy' hy j := by
  rcases info with ⟨hβ, hJy, sk⟩ | ⟨hβ, hJ, hT, st⟩ | ⟨hb, hJ2, hT2, rfl, rfl, rfl, st⟩
  · rcases Nat.lt_or_ge i₁ β with lt | ge
    · exact .inr (.inr (diff_of XP YP lt))
    · have eq : β = i₁ := by omega
      subst eq
      refine .inr (.inl (same_of XP YP (by omega) fun h1 hJ => ?_))
      rcases sk with st | hk
      · exact st
      · exfalso; have := hδ h1; omega
  · rcases Nat.lt_or_ge i₁ β with lt | ge
    · exact .inr (.inr (diff_of XP YP lt))
    · have eq : β = i₁ := by omega
      subst eq
      exact .inr (.inl (same_of XP YP (by omega) fun _ _ => st))
  · rcases Nat.lt_or_ge i₁ β with gt | le
    · exact .inr (.inr (diff_of XP YP gt))
    · have eq : β = i₁ := by omega
      subst eq
      rcases Nat.eq_zero_or_pos J₁ with hJ1 | hJ1
      · subst hJ1
        exact .inr (.inl (same_of XP YP le_rfl fun _ _ => st))
      · left
        obtain ⟨d01, -, px, -, j0, j1⟩ := XP
        refine entry_of _ (2 * J₁ + Tx + 6 + nx) (by omega) ?_ YP.1 ?_
        · have nn : (0:ℤ) ≤ J₁ * ((2 * J₁ + Tx + 6 + nx : ℤ) - J₁ - 4) :=
            mul_nonneg (by positivity) (by omega)
          have Tnn : (0:ℤ) ≤ Tx := by positivity
          rw [add_zero] at px; rw [px]; unfold price; linarith
        · rcases d01 with rfl | rfl
          · have := j0 rfl; omega
          · have := j1 rfl; omega

/-- X translated on B_{i,J} with J > 0: the lift to L_{i+1}. -/
theorem finish_lift {hx' hx hy' hy : ℤ} {i₁ J0 i₂ J₂ T₂ k j e β Jy Ty ny : ℕ}
    (hj : j = i₁ + J0 + 4) (h' : hx' = price i₁ J0 0 0) (h : hx = price i₁ (J0+1) 0 0)
    (ord : i₁ < i₂ ∨ (i₁ = i₂ ∧ (J0 + 1 < J₂ ∨ (J0 + 1 = J₂ ∧ 0 < T₂))))
    (pay : i₂ + J₂ + 4 + T₂ + 1 + k < j)
    (YP : YProf hy' hy e β Jy Ty ny) (info : YInfo hy' hy i₂ J₂ T₂ k β Jy Ty ny) :
    Entry hx' hy' j ∨ SameBlock hx' hx hy' hy j e ∨ DiffBlock hx' hx hy' hy j := by
  have i12 : i₁ < i₂ := by omega
  obtain ⟨u, rfl⟩ : ∃ u, J0 = u + 3 := ⟨J0 - 3, by omega⟩
  have XP := x3_lift i₁ u (by omega) h' h
  have same (hβ : β = i₁ + 1) : SameBlock hx' hx hy' hy j e := by
    subst hβ; exact same_of XP YP (Nat.zero_le _) fun h1 => by norm_num at h1
  have up : i₁ ≤ β := by
    rcases info with ⟨hβ, -⟩ | ⟨hβ, -⟩ | ⟨hβ, -⟩ <;> omega
  rcases Nat.lt_or_ge (i₁ + 1) β with lt | ge
  · exact .inr (.inr (diff_of XP YP lt))
  rcases Nat.lt_or_ge β (i₁ + 1) with lt2 | ge2
  · have eq : β = i₁ := by omega
    subst eq
    have hb : Jy = 0 ∧ Ty = 0 ∧ ny = 0 := by
      rcases info with ⟨hβ, -⟩ | ⟨hβ, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩
      · omega
      · omega
      · exact ⟨h1, h2, h3⟩
    obtain ⟨rfl, rfl, rfl⟩ := hb
    left
    refine entry_of β (2 * ((u + 3 : ℕ) : ℤ) + ((0:ℕ):ℤ) + 6 + ((0:ℕ):ℤ)) (by push_cast; omega)
      ?_ YP.1 (by push_cast; omega)
    rw [h']; unfold price
    have nn : (0:ℤ) ≤ ((u + 3 : ℕ) : ℤ) * ((2 * ((u + 3 : ℕ) : ℤ) + ((0:ℕ):ℤ) + 6 +
        ((0:ℕ):ℤ)) - ((u + 3 : ℕ) : ℤ) - 4) := mul_nonneg (by positivity) (by push_cast; omega)
    have z0 : ((0:ℕ):ℤ) = 0 := Nat.cast_zero
    linarith
  · exact .inr (.inl (same (by omega)))

/-- The case split with exact prices, below 7/4 and with y precision below j. -/
theorem assemble {hx' hx hy' hy : ℤ} {i₁ J₁ T₁ n i₂ J₂ T₂ k j e : ℕ}
    (ord : i₁ < i₂ ∨ (i₁ = i₂ ∧ (J₁ < J₂ ∨ (J₁ = J₂ ∧ T₁ < T₂))))
    (pay : i₂ + J₂ + 4 + T₂ + 1 + k < j)
    (i2pos : J₂ = 0 → T₂ = 0 → k = 0 → 0 < i₂)
    (X : DCases hx' hx j i₁ J₁ T₁ n) (Y : DCases hy' hy e i₂ J₂ T₂ k) :
    Entry hx' hy' j ∨ SameBlock hx' hx hy' hy j e ∨ DiffBlock hx' hx hy' hy j := by
  obtain ⟨β, Jy, Ty, ny, YP, info⟩ := y_data Y i2pos
  rcases X with ⟨m, rfl, hj, h', h⟩ | ⟨t, rfl, rfl, hj, h', h⟩ |
    ⟨J0, rfl, rfl, rfl, hj, h', h⟩ | ⟨rfl, rfl, rfl, hj, -⟩
  · exact finish_plain (x1_prof i₁ J₁ T₁ m hj h' h) (fun h1 => by norm_num at h1) ord pay YP info
  · exact finish_plain (x2_prof i₁ J₁ t hj h' h) (fun _ => by omega) ord pay YP info
  · exact finish_lift hj h' h ord pay YP info
  · exfalso; omega

/-! ## The leaf -/

/-- Payment (9) at y itself: the reference reaches 𝒞(b,k), b > a, at time q with precision
h(b)+1+k; enough when that precision is at least j. -/
theorem paid_at_y {P F r a b : ℚ} {N p q i k : ℕ} (c : Comparison P F r a b N p q i k)
    (ab : a < b) (pay : N - p ≤ hmax b + 1 + k) : Paid r a N p := by
  obtain ⟨fb, -, wr⟩ := c.lr
  obtain ⟨qN, gy⟩ := StrictCharts.lag_grid c.lr c.gr
  have : N - q ≤ hmax b + 1 + k :=
    le_of_not_gt fun h => gy.2 _ h (ReferenceBit.cell_grid fb k)
  exact ⟨b, q, k, hmax b + 1 + k, fb, wr.to_trace, .inl ⟨ab, rfl⟩, pay, by omega⟩

/-- **MiddleWalk below 7/4**: the leaf's disjunction for every comparison with b < 7/4. -/
theorem walk_low {P F r a b : ℚ} {N p q i k : ℕ} (c : Comparison P F r a b N p q i k)
    (ab : a < b) (al : 3/2 ≤ a) (au : a < 7/4) (bu : b < 7/4) :
    Paid r a N p ∨
    Entry (hmax (cellR a i - bit (N-p))) (hmax (cellR b k - bit (N-q))) ((N-p : ℕ) : ℤ) ∨
    SameBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ) ((N-q : ℕ) : ℤ) ∨
    DiffBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ) := by
  by_cases pay : N - p ≤ hmax b + 1 + k
  · exact .inl (paid_at_y c ab pay)
  right
  rw [not_le] at pay
  obtain ⟨fa, -, wf⟩ := c.lf
  obtain ⟨fb, -, wr⟩ := c.lr
  obtain ⟨-, gx⟩ := StrictCharts.lag_grid c.lf c.gf
  obtain ⟨-, gy⟩ := StrictCharts.lag_grid c.lr c.gr
  have xP : cellR a i < P := (trace_le wf.to_trace le_rfl).trans_lt c.fp
  have yP : cellR b k < P := (trace_le wr.to_trace le_rfl).trans_lt c.rp
  obtain ⟨i₁, J₁, T₁, rfl⟩ := classify fa al au
  obtain ⟨i₂, J₂, T₂, rfl⟩ := classify fb (by linarith) bu
  have hb := (PriceLaws.block_bases i₂ J₂ T₂).2.1
  rw [hb] at pay
  have i2pos : J₂ = 0 → T₂ = 0 → k = 0 → 0 < i₂ := by
    intro hJ hT _
    subst hJ hT
    by_contra h0
    have : i₂ = 0 := by omega
    subst this
    have e : Theorem6.S^[0] (blockBase 0 0) = 3/2 := by
      simp only [Function.iterate_zero, id_eq, PriceLaws.blockBase_zero, PriceLaws.L_zero]
    linarith
  exact assemble (order ab) pay i2pos
    (drop c.ih i₁ J₁ T₁ i (N-p) rfl gx xP) (drop c.ih i₂ J₂ T₂ k (N-q) rfl gy yP)

/-- `EntryWalk` covers comparisons with `7/4 ≤ b` and y precision below `N−p`, the case left by `walk_low` and `paid_at_y`. -/
structure EntryWalk : Prop where
  walk : ∀ {P F r a b : ℚ} {N p q i k : ℕ}, Comparison P F r a b N p q i k →
    IsFusible r → a < b → 3/2 ≤ a → a < 7/4 → 7/4 ≤ b → hmax b + 1 + k < N - p →
    Paid r a N p ∨
    Entry (hmax (cellR a i - bit (N-p))) (hmax (cellR b k - bit (N-q))) ((N-p : ℕ) : ℤ) ∨
    SameBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ) ((N-q : ℕ) : ℤ) ∨
    DiffBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ)

/-- **The leaf**: `L_middle.MiddleWalk` exactly as stated, under `EntryWalk`. -/
theorem middleWalk_proved (h : EntryWalk) : MiddleWalk := by
  refine ⟨fun {P F r a b N p q i k} c fr ab al au => ?_⟩
  rcases lt_or_ge b (7/4) with bu | bu
  · exact walk_low c ab al au bu
  · by_cases pay : N - p ≤ hmax b + 1 + k
    · exact .inl (paid_at_y c ab pay)
    · exact h.walk c fr ab al au bu (by omega)

/-- The Middle slot (corrected by `IsFusible r`: `L_middle.MiddleR`) under `EntryWalk`. -/
theorem middle_of_entry (h : EntryWalk) : MiddleR := middle_proved (middleWalk_proved h)

#print axioms classify
#print axioms drop
#print axioms walk_low
#print axioms middleWalk_proved
#print axioms middle_of_entry
