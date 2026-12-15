module

public import Fusible.Integration
public import Fusible.PriceLaws
public import Fusible.StoppedSync
public import Fusible.LMiddleArith

@[expose] public section

/-! Middle slot of `Integration`.

* `MiddleR` is the slot `Integration.Middle` with one added argument `IsFusible r`: the "pays" sub-cases close by payment (9), which
  prices r. The caller `Integration.infinite_case` has it as `h.ref_fusible`.
* `MiddleWalk` is the one named hypothesis: the walk and visit facts. For each
  comparison in the middle range it supplies either the visit that (9) needs, or the numbers
  of one of the three priced cases (entry, same block, different blocks).
* `middle_proved: MiddleWalk → MiddleR` is proved here: (9) through
  `StoppedSync.replacement` against strict failure, and the three inequalities of
  (module `LMiddleArith`) on the gate polynomial `PriceLaws.gateH`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_middle
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
open Integration (Comparison Middle)
open PriceLaws (gateH blockA blockB blockA_eq)
noncomputable section

/-- `Integration.Middle` with `IsFusible r` added (the only change). -/
def MiddleR : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → IsFusible r → a < b → 3/2 ≤ a → a < 7/4 → False

/-- The premise of payment (9): the r walk visits `cellR y k` at time s,
y ≥ a, with precision (y > a) or least depth (y = a) B ≥ j = N−p and s+B ≥ N. -/
def Paid (r a : ℚ) (N p : ℕ) : Prop :=
  ∃ (y : ℚ) (s k B : ℕ), IsFusible y ∧ CellTrace 1 r s (cellR y k) ∧
    ((a < y ∧ B = hmax y + 1 + k) ∨ (a = y ∧ LeastGrid (cellR y k) B)) ∧
    N - p ≤ B ∧ N ≤ s + B

/-- Numbers of the entry case. hx', hy' are the heights of x', y', j = N−p.
y' is (or, after an approach of s ≤ (K−5)(K−2)/2 ≤ m²/2 steps, one step later becomes) the
translate on L_m of price H_m(6); x' is in a block i ≥ m and is not that translate, so after
reducing to block m its price is at least H_m(P₁) with P₁ ≥ 7 and j ≤ P₁+m+2. -/
def Entry (hx' hy' j : ℤ) : Prop :=
  ∃ (m s : ℕ) (P1 : ℤ), 7 ≤ P1 ∧ 2 * (s : ℤ) ≤ (m : ℤ) ^ 2 ∧ gateH m P1 ≤ hx' ∧
    hy' ≤ s + 1 + gateH m 6 ∧ j ≤ P1 + m + 2

/-- Numbers of the common-block case: price (16) of x' (possibly lifted:
`lift` = 1) and of y', the two increments, J' ≥ J, the depth bound
T₁ ≤ e'−i−2, and the bound on j (δ = 0) or its value (δ = 1, translated successor). The
`tie` field is the two-index erasure lead when δ = 1 and J' = J. -/
def SameBlock (hx' hx hy' hy j e : ℤ) : Prop :=
  ∃ (i J T J' T1 : ℕ) (P1 Q δ lift : ℤ), (δ = 0 ∨ δ = 1) ∧ (lift = 0 ∨ lift = 1) ∧
    hx' + lift = gateH i P1 + J * (P1 - J - 4) + T ∧
    hx - hx' = 2 * blockA i * P1 + blockA i + blockB i + J + δ ∧
    hy' = gateH i Q + J' * (Q - J' - 4) + T1 ∧
    2 * blockA i * Q + blockA i + blockB i + J' ≤ hy - hy' ∧
    (δ = 1 → J' = J → 2 * blockA i * Q + blockA i + blockB i + J' + 1 ≤ hy - hy') ∧
    J ≤ J' ∧ (T1 : ℤ) + i + 2 ≤ e ∧ 6 ≤ Q ∧
    (δ = 0 → j + J ≤ P1 + i) ∧ (δ = 1 → j = i + J + 5 + T)

/-- Numbers of the different-block case: price (16) of x' (possibly lifted),
its increment, J ≤ P₁/2 (P₁ ≥ 2J+T+6) and j ≤ P₁+i+1; y' reaches L_{i+1} at precision
K ≥ i+6 after s ≤ K²/2 steps, gate price (Q/2−2)² + H_i(Q) with Q = 2(K−i), and y gains at
least H_i(Q+2) − H_i(Q) by the recurrence and stopped synchronization. -/
def DiffBlock (hx' hx hy' hy j : ℤ) : Prop :=
  ∃ (i J T K s : ℕ) (P1 δ lift : ℤ), (δ = 0 ∨ δ = 1) ∧ (lift = 0 ∨ lift = 1) ∧
    i + 6 ≤ K ∧
    hx' + lift = gateH i P1 + J * (P1 - J - 4) + T ∧
    hx - hx' = 2 * blockA i * P1 + blockA i + blockB i + J + δ ∧
    2 * (J : ℤ) + T + 6 ≤ P1 ∧ j ≤ P1 + i + 1 ∧
    hy' ≤ s + ((K : ℤ) - i - 2) ^ 2 + gateH i (2 * ((K : ℤ) - i)) ∧
    2 * (s : ℤ) ≤ (K : ℤ) ^ 2 ∧
    gateH i (2 * ((K : ℤ) - i) + 2) - gateH i (2 * ((K : ℤ) - i)) ≤ hy - hy'

/-- **The named hypothesis**: the walk and visit facts. For a comparison
in the middle range, x = 𝒞(a,i), x' = x − b_j, y = 𝒞(b,k), y' = y − b_{e'} with j = N−p,
e' = N−q, one of: the payment visit (9) (identical translate, grid visit at L_{i+1}, visit
to L_i); the entry numbers; the common-block numbers; the different-block numbers. -/
structure MiddleWalk : Prop where
  walk : ∀ {P F r a b : ℚ} {N p q i k : ℕ}, Comparison P F r a b N p q i k →
    IsFusible r → a < b → 3/2 ≤ a → a < 7/4 →
    Paid r a N p ∨
    Entry (hmax (cellR a i - bit (N-p))) (hmax (cellR b k - bit (N-q))) ((N-p : ℕ) : ℤ) ∨
    SameBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ) ((N-q : ℕ) : ℤ) ∨
    DiffBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ)

theorem blockA_ge (i : ℕ) : 1 + (i : ℤ) + (i : ℤ) ^ 2 ≤ blockA i := by
  induction i with
  | zero => simp [blockA]
  | succ n ih =>
    show 1 + ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) ^ 2 ≤ 4 * blockA n + 1
    push_cast
    nlinarith [sq_nonneg (n : ℤ)]

theorem blockB_ge (i : ℕ) : -blockA i ≤ blockB i := by
  have h3 := blockA_eq i
  have h4 : (4 : ℤ) ^ (i + 1) = ((2 : ℤ) ^ (i + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have t0 : (0 : ℤ) < 2 ^ (i + 1) := by positivity
  unfold blockB
  nlinarith [sq_nonneg ((2 : ℤ) ^ (i + 1) - 2)]

theorem gateH_eq (i : ℕ) : ∀ z, gateH i z = blockA i * z ^ 2 + blockB i * z + (4 * i + 2) := by
  intro z; unfold gateH; ring

/-- A positive height forces membership (hmax of a non-fusible point is sSup ∅ = 0). -/
theorem fusible_of_hmax_pos {z : ℚ} (h : 0 < hmax z) : IsFusible z := by
  by_contra nf
  have e : {n | FusH z n} = (∅ : Set ℕ) := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hn => nf (FusH.isFusible hn)
  have : hmax z = 0 := by unfold hmax; rw [e]; simp
  omega

/-- The Middle slot (corrected by `IsFusible r`) under the walk hypothesis. -/
theorem middle_proved (w : MiddleWalk) : MiddleR := by
  intro P F r a b N p q i k c fr ab al au
  have pq := c.time
  have qN := c.positive
  have first := c.first
  have second := c.second
  rcases w.walk c fr ab al au with paid | entry | same | diff
  · obtain ⟨y, s, k', B, fy, visit, atVisit, enough, time⟩ := paid
    have ff : IsFusible F := fusible_of_hmax_pos (by have := c.fail; omega)
    have := (StoppedSync.replacement c.ih ff c.fp c.f2 c.gf fr c.rp c.lf.1 c.lf.2.1 fy
      c.lf.2.2 visit atVisit enough time).1
    exact absurd c.fail (not_lt.mpr this)
  · obtain ⟨m, s, P1, P7, s2, px, py, jb⟩ := entry
    exact entry_arith (gateH_eq m) (blockA_ge m) (blockB_ge m) (by positivity) P7 s2
      (e := ((N - q : ℕ) : ℤ)) (by positivity) px py jb (by omega)
  · obtain ⟨i', J, T, J', T1, P1, Q, δ, lift, δ01, l01, px, ix, py, iy, tie, JJ, depth, Q6,
      j0, j1⟩ := same
    exact same_block_arith (gateH_eq i') (by have := blockA_ge i'; nlinarith [sq_nonneg (i' : ℤ)])
      (blockB_ge i') (by positivity) (by positivity) (by omega) δ01 px ix py iy (fun h1 h2 => tie h1 (by exact_mod_cast h2))
      (by exact_mod_cast JJ) depth Q6 j0 j1 (by omega) (by omega)
  · obtain ⟨i', J, T, K, s, P1, δ, lift, δ01, l01, K6, px, ix, JP, jb, py, s2, iy⟩ := diff
    exact diff_block_arith (gateH_eq i') (blockA_ge i') (blockB_ge i') (by positivity)
      (by positivity) (by positivity) (by positivity) (by omega) (by omega)
      (e := ((N - q : ℕ) : ℤ)) (by omega) (by exact_mod_cast K6) px ix JP jb py s2 iy
      (by omega) (by omega)

#print axioms blockA_ge
#print axioms blockB_ge
#print axioms fusible_of_hmax_pos
#print axioms middle_proved

