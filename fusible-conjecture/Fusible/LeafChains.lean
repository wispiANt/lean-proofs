module

public import Fusible.LeafTwoArmWalk

@[expose] public section

/-! # `LeafChains` · tools for FixedChain and RemovalChain, and the shift's case split

`Leaf_twoarmwalk.FixedChain` and `Leaf_twoarmwalk.RemovalChain`
 ask for a `Chain` (erase one binary unit, then run) from the visited base
to the new projection, with a precision gain. This module compiles what every such chain is
built, and the case split of the fixed-lag shift:

* `chain_trans`: chains compose (precision and step counts carry through).
* `rung`: one erasure with no run (`u = 0`): from y at precision p to w = y − b_c.
* `limit_gain`, `limit_rung` ("a one-place precision gain at a limit"): landing on a
  limit w whose least grid is at least g gives precision at least p + g + 2 − c. Uses ENX Lemma 2.16
  (`EnxLimit.limit_grid`: a limit lies on a grid below its height).
* `mx_eq`, `shift_split`: the moved bit of Y is `b_{ctop}` with
  `ctop = m_x + σ − 1` (σ = 1 on the larger side, s+1 on the smaller), the moving margin is
  `K − ctop − j_y`, and under `Cond` either `ctop ≤ K` (the first shift is resolved at the visit's
  precision) or `ctop = K + 1` with new run length `I ≥ 1` (the zero-margin run end; the run
  clause is `Leaf_fixedtrace.runClause`, reused).

Nothing is restated: chains are `Leaf_twoarmwalk.Chain`, states `CWDouble.Mid`, clocks
`Leaf_onemove.clx`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_chains
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx)
open Leaf_twoarmwalk (Chain)
noncomputable section

/-! ## Composing chains -/

/-- **Chains compose.** The second chain starts at the first one's final base and precision. -/
theorem chain_trans {y z w : ℚ} {p q r d e : ℕ} (h1 : Chain y p z q d) (h2 : Chain z q w r e) :
    Chain y p w r (d + e) := by
  revert h2
  induction h1 with
  | nil y p => intro h2; simpa using h2
  | @seg y z' w' p q' d' c u fy y0 grid cp choice fz one shape tail ih =>
    intro h2
    have h := Chain.seg fy y0 grid cp choice fz one shape (ih h2)
    rwa [show d' + e + 1 + u = d' + 1 + u + e by omega] at h

/-- **One rung: an erasure with no run.** From y at precision p, erase `b_c` (c on y's grid, at most
p, the last digit at a successor) and land on `w = y − b_c` at precision `hmax w + 1 + (p − c)`, in
one segment (`counted_cell_erasure`, via `Leaf_twoarmwalk.chain_walk`). -/
theorem rung {y w : ℚ} {p c : ℕ} (fy : IsFusible y) (y0 : 0 < y) (grid : EnxLimit.Grid y c)
    (cp : c ≤ p) (choice : IsSucc y → ∀ j < c, ¬ EnxLimit.Grid y j)
    (fw : IsFusible w) (one : 1 ≤ w) (shape : y - bit c = w) :
    Chain y p w (hmax w + 1 + (p - c)) 1 := by
  have h := Chain.seg (u := 0) fy y0 grid cp choice fw one
    (by rw [RunWords.sj_zero]; exact shape) (Chain.nil w (hmax w + 0 + 1 + (p - c)))
  simpa using h

/-! ## The gain at a limit landing -/

/-- **A limit is higher than its least grid** (ENX Lemma 2.16, `EnxLimit.limit_grid`): a limit on
no grid below g has height at least g + 1. -/
theorem limit_gain {w : ℚ} {g : ℕ} (lw : Limit w) (exact : ∀ n < g, ¬ EnxLimit.Grid w n) :
    g + 1 ≤ hmax w := by
  obtain ⟨n, hn, gn⟩ := EnxLimit.limit_grid w lw.1 (EnxLimit.leftLim_of_lim lw.1 lw.2.1 lw.2.2)
  by_contra h
  exact exact n (by omega) gn

/-- **A rung landing on a limit gains** ("a one-place precision gain at a limit"):
erasing `b_c` and landing on a limit w on no grid below g gives precision q with
`p + g + 2 ≤ q + c`. With `c ≤ g + 1` this is a gain of at least one place. -/
theorem limit_rung {y w : ℚ} {p c g : ℕ} (fy : IsFusible y) (y0 : 0 < y) (grid : EnxLimit.Grid y c)
    (cp : c ≤ p) (choice : IsSucc y → ∀ j < c, ¬ EnxLimit.Grid y j)
    (lw : Limit w) (one : 1 ≤ w) (shape : y - bit c = w) (exact : ∀ n < g, ¬ EnxLimit.Grid w n) :
    ∃ q, Chain y p w q 1 ∧ p + g + 2 ≤ q + c := by
  have hg := limit_gain lw exact
  exact ⟨_, rung fy y0 grid cp choice lw.1 one shape, by omega⟩

/-! ## The shift's case split -/

variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ}

/-- **The moved bit of Y**: arm x's stage drops by `b_{m_x}` (`XLowered`, with
`m_x = clx m − 1` read before the delayed increment), and Y moves by that over `2^σ`, σ = 1 on the
larger side, s + 1 on the smaller. So Y's first shift is `b_{ctop}` with `ctop = clx m + σ − 1`. -/
def ctop (m : Mid P v x y gx gy c R) : ℕ := bif m.flip then clx m + m.s else clx m

/-- **The moving margin in terms of the moved bit** ((11)): `m_x = K − ctop − j_y` on either
side. -/
theorem mx_eq (m : Mid P v x y gx gy c R) : m.mx = (m.K : ℤ) - (ctop m : ℤ) - (m.jy : ℤ) := by
  unfold Mid.mx Mid.jy Mid.A0 Mid.B0 ctop clx
  cases hf : m.flip
  · simp only [cond_false]
  · simp only [cond_true]; push_cast; ring

/-- The shift bit read through `XLowered`: `b_{m_x} / 2^σ = b_{ctop}`. -/
theorem shift_bit (m : Mid P v x y gx gy c R) (one : 1 ≤ clx m) :
    bit (clx m - 1) / 2 ^ (bif m.flip then m.s + 1 else 1) = bit (ctop m) := by
  rw [ColumnWalkCore.bit_eq, ColumnWalkCore.bit_eq]
  unfold ctop
  cases hf : m.flip <;> simp only [cond_true, cond_false]
  · rw [div_div, ← pow_add, Nat.sub_add_cancel one]
  · rw [div_div, ← pow_add, show clx m - 1 + (m.s + 1) = clx m + m.s by omega]

/-- **The case split of the one limit change, PROVED.** At a visited state with a
limit on the moving side (`jx = 0`) and `Cond`, either the first shift `b_{ctop}` is within the
visit's precision (`ctop ≤ K`: "with moving margin at least one, fixed lag resolves the first
shift"), or `ctop = K + 1` and the new run length is positive ("if the moving margin
is zero and its core eligible, it must be a run end, with positive new run length",
through `Leaf_fixedtrace.runClause`). In the second case `b_K = 2 b_{K+1}`: the first half tick and
the equal shift of the new run's last step make the landing `Y − b_K`. -/
theorem shift_split {X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l)
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {R1 : ℚ}
    (m : Mid P v x y k gy (k+1) R) (j0 : m.jx = 0) (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) :
    ctop m ≤ m.K ∨ (ctop m = m.K + 1 ∧ 1 ≤ m1.jx) := by
  have e := mx_eq m
  have lo : -1 ≤ m.mx := by
    rcases cond with h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  rcases Leaf_fixedtrace.runClause data hk kl arms dx m j0 cond m1 with h | h
  · left; omega
  · by_cases hc : ctop m ≤ m.K
    · exact Or.inl hc
    · right; exact ⟨by omega, h⟩

#print axioms chain_trans
#print axioms rung
#print axioms limit_gain
#print axioms limit_rung
#print axioms mx_eq
#print axioms shift_bit
#print axioms shift_split

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_chains
