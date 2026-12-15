module

public import Fusible.S3Core
public import Fusible.CShape
public import Fusible.S3Project

@[expose] public section

/-!
# `LeafEntryWitness` · the entry lemma's actual-ceiling witness

The entry lemma: there is a stage γ between β and α with `Z = N(γ,α) ≤ B`, `ν(Z) ≤ k` and
`s₀ = s(γ,α) ≤ p_B + [i_B > 0]`. The proof is the entry lemma's induction, on B's strict lag, for a
lower argument `x ≥ β` and an upper point B with a strict lag to a cell of β:
* `x < β+1`: γ = β, Z = β+1, lag zero.
* x in the window `[E_n, E_{n+1})` of its strip base z, with `k < ν(E_{n+1})`: γ = x−1+bit k
  (a fusible by rounding `S z`), Z = x + bit k, lag zero. This covers the entry lemma's "J ≥ k, x is the
  lower edge" branch: `i > 0` gives γ = S z, `i = 0` gives γ = z + bit k.
* `ν(E_{n+1}) ≤ k` and `E_{n+1} ≤ B`: γ = z, Z = E_{n+1}, lag one.
* `ν(E_{n+1}) ≤ k` and `B < E_{n+1}`: B is strictly inside the window, so its lag is positive.
  Recurse on `T x, T B` (grid k−1, lag p_B−1) and lift the witness through the window.

Only IH P is used: no attainment, frame or walk. Names reused, never restated:
`S3Project.First`, `S3Project.Lag`, `S3Project.Projection`, `StrictCharts.StrictLag`,
`InteriorPrefix`, `S3Core.CeilingCore`, `S3Core.clock`, `Shape.rounded`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
noncomputable section

/-- The conclusion of the entry lemma for a lower argument x, upper point B, grid k and
lag allowance L: a stage `β ≤ γ ≤ x`, the first stage-γ point Z above x with `Z ≤ B` on grid
k, and the threshold lag `s(γ,x) ≤ L`. -/
def Witness (β : OmegaBase) (x B : ℚ) (k L : ℕ) : Prop :=
  ∃ (γ : OmegaBase) (Z : ℚ) (s : ℕ), β.val ≤ γ.val ∧ γ.val ≤ x ∧ S3Project.First γ x Z ∧
    Z ≤ B ∧ EnxLimit.Grid Z k ∧ S3Project.Lag γ x s ∧ s ≤ L

theorem prefix_cases {x z : ℚ} {p : ℕ} (w : InteriorPrefix x p z) :
    (p = 0 ∧ x = z) ∨ (∃ q, p = q + 1 ∧ 2 ≤ x ∧ ¬ Bottom x ∧ InteriorPrefix (T x) q z) := by
  cases w with
  | nil => exact .inl ⟨rfl, rfl⟩
  | step a b c => exact .inr ⟨_, rfl, a, b, c⟩

theorem grid_double {u : ℚ} {m : ℕ} (g : EnxLimit.Grid u (m+1)) : EnxLimit.Grid (2*u) m := by
  obtain ⟨z, eq⟩ := g
  exact ⟨z, by rw [eq, pow_succ]; ring⟩

theorem grid_half {u : ℚ} {m : ℕ} (g : EnxLimit.Grid u m) : EnxLimit.Grid (u/2) (m+1) := by
  obtain ⟨z, eq⟩ := g
  exact ⟨z, by rw [eq, pow_succ]; ring⟩

theorem ref_aff (u w a : ℚ) (n : ℕ) : ref u a n - ref w a n = 2 * (u - w) := by
  unfold ref partner
  ring

/-- **The entry lemma's actual-ceiling witness**, in the entry lemma's "slightly
more general problem": a fusible lower argument `β ≤ x < B ≤ P`, both on grid k, where B has a
strict lag p to the cell `C(β, i_B)`. The lag allowance is `p + [i_B > 0]`. -/
theorem entry_witness {P : ℚ} (ih : IH P) (β : OmegaBase) {iB : ℕ} :
    ∀ (p : ℕ) {x B : ℚ} {k : ℕ}, IsFusible x → β.val ≤ x → x < B → B ≤ P →
      EnxLimit.Grid x k → EnxLimit.Grid B k → InteriorPrefix B p (cellR β.val iB) →
      Witness β x B k (p + if 0 < iB then 1 else 0) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p IHp =>
  intro x B k fx βx xB BP gx gB pre
  have fβ := β.2.1
  have β1 := β.2.2
  have Bβ : β.val + 1 ≤ B := by
    have h1 := StrictCharts.prefix_le pre
    have h2 := (ReferenceBit.cell_bounds β.val iB).1
    linarith
  have ihle : ∀ {u : ℚ}, u ≤ P → IH u := fun {u} uP t ft lt => ih t ft (lt.trans_le uP)
  -- the translate γ+1 is the first stage-γ point above any x < γ+1
  have translate_first : ∀ (γ : OmegaBase), x < γ.val + 1 → γ.val + 1 ≤ B →
      S3Project.First γ x (γ.val + 1) := by
    intro γ xlt le
    refine ⟨xlt, orderedOmegaDerivative_translate γ γ.2.1 le_rfl, fun y _ wy => ?_⟩
    by_cases yP : y ≤ P
    · exact orderedOmegaDerivative_first γ (ihle yP) wy
    · push Not at yP
      linarith
  by_cases low : x < β.val + 1
  · -- x < β+1: use β+1 directly; ν(β) ≤ k by the strict grid pair down from B
    have gβ : EnxLimit.Grid β.val k := by
      classical
      have ex : ∃ m, EnxLimit.Grid B m := ⟨k, gB⟩
      have lg : LeastGrid B (Nat.find ex) :=
        ⟨Nat.find_spec ex, fun j lt => Nat.find_min ex lt⟩
      have mk : Nat.find ex ≤ k := Nat.find_min' ex gB
      have w : StrictCharts.StrictLag B p β.val iB := ⟨fβ, β1, pre⟩
      rcases StrictCharts.lag_reduced_depth w lg with ⟨-, h⟩ | ⟨-, h⟩
      · exact gUp h.1 (by omega)
      · exact Splits.gridF fβ (by omega)
    refine ⟨β, β.val + 1, 0, le_rfl, βx, translate_first β low Bβ, Bβ, gAdd gβ (gOne k),
      ⟨by rw [Function.iterate_zero_apply]; exact low,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩, Nat.zero_le _⟩
  push Not at low
  have x1 : 1 ≤ x := by linarith
  have iv := strip_spec x1
  set z := base x with hz
  set n := idx x with hn
  have fz : IsFusible z := iv.1
  have lo : Theorem6.edge z n ≤ x := by
    simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x < Theorem6.edge z (n+1) := by
    simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
  have βz : β.val ≤ z := (base_spec x1).2.2 _ fβ (by linarith)
  have z1 : 1 ≤ z := β1.trans βz
  have cb := ReferenceBit.cell_bounds z n
  have zx : z + 1 ≤ x := le_trans cb.1 lo
  have ev : Theorem6.edge z n = z + gapOf z + 1 - bit (hmax z + 1 + n) :=
    ReferenceBit.cell_value z n
  have wE : Theorem6.edge z (n+1) = Theorem6.edge z n + bit (hmax z + 1 + n + 1) :=
    ReferenceBit.cell_width z n
  have bs := bit_succ (hmax z + 1 + n)
  have b1 : bit (hmax z + 1 + n) ≤ 1 :=
    (bit_le (Nat.zero_le _)).trans (by simp [Theorem6.bit])
  have Tx : T x = ref x z n := StrictCharts.half_open fz lo hi
  have refTop : ref (Theorem6.edge z (n+1)) z n = z + 1 := StrictCharts.affine_top z n
  -- T x lies in [z, z+1)
  have rE := ref_aff x (Theorem6.edge z (n+1)) z n
  rw [refTop] at rE
  have Txz : z ≤ T x := by rw [Tx]; linarith
  have Txlt : T x < z + 1 := by rw [Tx]; linarith
  by_cases fine : hmax z + 2 + n ≤ k
  swap
  · -- coarse window (the entry lemma "J ≥ k"): γ = x − 1 + bit k by rounding S z, lag zero
    push Not at fine
    have bk : bit (hmax z + 1 + n) ≤ bit k := bit_le (by omega)
    have bkp := bit_pos k
    have bk1 : bit k ≤ 1 := (bit_le (Nat.zero_le k)).trans (by simp [Theorem6.bit])
    have xS : x < z + gapOf z + 1 := hi.trans (ReferenceBit.cell_bounds z (n+1)).2
    have gγ : EnxLimit.Grid (x - 1 + bit k) k := gAdd (gSub gx (gOne k)) (gPow k k le_rfl)
    have fγ : IsFusible (x - 1 + bit k) :=
      Shape.rounded (succ_eq fz).1 gγ (by linarith)
        (by change x - 1 + bit k - bit k < z + gapOf z; linarith)
        (by change z + gapOf z < x - 1 + bit k + bit k; linarith)
    let γ : OmegaBase := ⟨x - 1 + bit k, fγ, by linarith⟩
    have step : x + bit k ≤ B := gStep gx gB xB
    have ZB : γ.val + 1 ≤ B := by change x - 1 + bit k + 1 ≤ B; linarith
    have xγ : x < γ.val + 1 := by change x < x - 1 + bit k + 1; linarith
    refine ⟨γ, γ.val + 1, 0, by change β.val ≤ x - 1 + bit k; linarith,
      by change x - 1 + bit k ≤ x; linarith, translate_first γ xγ ZB, ZB, gAdd gγ (gOne k),
      ⟨by rw [Function.iterate_zero_apply]; exact xγ,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩, Nat.zero_le _⟩
  by_cases far : Theorem6.edge z (n+1) ≤ B
  · -- B at or past the next edge (the entry lemma "B ≥ E and J < k"): γ = z, Z = E, lag one
    let γ : OmegaBase := ⟨z, fz, z1⟩
    have pos : 1 ≤ p + (if 0 < iB then 1 else 0) := by
      rcases prefix_cases pre with ⟨p0, Beq⟩ | ⟨q, pq, -⟩
      · split_ifs with h0
        · omega
        · exfalso
          have i0 : iB = 0 := by omega
          rw [i0] at Beq
          have e0 : cellR β.val 0 = β.val + 1 := Theorem6.edge_zero β.val
          rw [e0] at Beq
          linarith
      · split_ifs <;> omega
    refine ⟨γ, Theorem6.edge z (n+1), 1, βz, (by show z ≤ x; linarith), ⟨hi, ?_, ?_⟩, far, ?_, ?_, pos⟩
    · exact orderedOmegaDerivative_bottom γ (n+1) fz le_rfl
    · intro y xy wy
      by_contra yE
      push Not at yE
      have ylo : Theorem6.edge z n < y := lo.trans_lt xy
      have yP : y ≤ P := by linarith
      have wr := (orderedOmegaDerivative_window_iff γ ih fz ylo yE yP).mp wy
      have ry := ref_aff y (Theorem6.edge z (n+1)) z n
      rw [refTop] at ry
      have rP : ref y z n ≤ P := by linarith
      have g1 : z + 1 ≤ ref y z n := orderedOmegaDerivative_first γ (ihle rP) wr
      linarith
    · exact gUp (ReferenceBit.cell_grid fz (n+1)) (by omega)
    · refine ⟨by rw [Function.iterate_one]; exact Txlt, fun i hi => ?_⟩
      have i0 : i = 0 := by omega
      subst i0
      rw [Function.iterate_zero_apply]
      exact zx
  · -- B strictly inside the window: recurse on T x, T B and lift
    push Not at far
    have Blo : Theorem6.edge z n < B := lo.trans_lt xB
    rcases prefix_cases pre with ⟨-, Beq⟩ | ⟨q, rfl, B2, Bnb, tail⟩
    · exfalso
      have e1 : Theorem6.edge β.val iB ≤ B := le_of_eq (by rw [Beq]; try rfl)
      have e2 : B < Theorem6.edge β.val (iB+1) := by
        rw [Beq]; exact Theorem6.edge_strict β.val (Nat.lt_succ_self iB)
      have l1 := StrictCharts.window_labels fz Blo.le far
      have l2 := StrictCharts.window_labels fβ e1 e2
      have hzβ : z = β.val := l1.1.symm.trans l2.1
      have hnι : n = iB := l1.2.symm.trans l2.2
      have hB : B = Theorem6.edge z n := by rw [hzβ, hnι, Beq]; try rfl
      linarith
    obtain ⟨bound, -, gTB, -⟩ := StrictProof.stripTick B2 Bnb gB
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have gTB' : EnxLimit.Grid (T B) j := by simpa using gTB
    have TB : T B = ref B z n := StrictCharts.half_open fz (lo.trans xB.le) far
    have TxB : T B - T x = 2 * (B - x) := by rw [TB, Tx]; exact ref_aff B x z n
    have gTx : EnxLimit.Grid (T x) j := by
      have e : T x = T B - 2 * (B - x) := by linarith
      rw [e]
      exact gSub gTB' (grid_double (gSub gB gx))
    have fTx : IsFusible (T x) := (ih x fx (by linarith) _ _ _ iv).1
    have TBB : T B < B := T_lt (by linarith)
    obtain ⟨γ, Z', s', βγ, γTx, first', ZTB, gZ', lag', sle⟩ :=
      IHp q (Nat.lt_succ_self q) fTx (βz.trans Txz) (by linarith) (by linarith) gTx gTB' tail
    have TBz : T B < z + 1 := by
      have := ref_aff B (Theorem6.edge z (n+1)) z n
      rw [refTop] at this
      rw [TB]; linarith
    have Zx : x < x + (Z' - T x) / 2 := by linarith [first'.1]
    have ZB : x + (Z' - T x) / 2 ≤ B := by linarith
    have refZ : ref (x + (Z' - T x) / 2) z n = Z' := by
      have := ref_aff (x + (Z' - T x) / 2) x z n
      linarith
    have γZ' : γ.val + 1 ≤ Z' := orderedOmegaDerivative_first γ (ihle (by linarith)) first'.2.1
    refine ⟨γ, x + (Z' - T x) / 2, s' + 1, βγ, by linarith [T_lt x1], ⟨Zx, ?_, ?_⟩, ZB,
      gAdd gx (grid_half (gSub gZ' gTx)), ⟨?_, ?_⟩, ?_⟩
    · exact StrictCharts.closed_stage fz (lo.trans Zx.le) (ZB.trans far.le)
        (by rw [refZ]; exact first'.2.1)
    · intro y xy wy
      by_contra yZ
      push Not at yZ
      have ylo : Theorem6.edge z n < y := lo.trans_lt xy
      have yhi : y < Theorem6.edge z (n+1) := by linarith
      have yP : y ≤ P := by linarith
      have wr := (orderedOmegaDerivative_window_iff γ ih fz ylo yhi yP).mp wy
      have r1 := ref_aff y x z n
      have r2 := ref_aff y (x + (Z' - T x) / 2) z n
      have up : Z' ≤ ref y z n := first'.2.2 _ (by linarith) wr
      linarith
    · rw [Function.iterate_succ_apply]
      exact lag'.1
    · intro i hi
      rcases i with _ | i
      · rw [Function.iterate_zero_apply]
        linarith
      · rw [Function.iterate_succ_apply]
        exact lag'.2 i (by omega)
    · split_ifs at sle ⊢ <;> omega

/-- **The entry lemma at the ceiling cores**: for the ordered ceiling cores of A and B on
grid k with `α < B ≤ P`, there is a stage `β ≤ γ ≤ α` whose projection (10) at α has first
witness `Z = N(γ,α) ≤ B` on grid k and lag `s₀ = s(γ,α) ≤ p_B + [i_B > 0]`, i.e.
`s₀ + m_B ≤ k + 1` with `m_B = S3Core.clock k p_B i_B`. -/
theorem entry_core {P v A B : ℚ} {k : ℕ} (ih : IH P) (cA : S3Core.CeilingCore P v A k)
    (cB : S3Core.CeilingCore P v B k) (order : cB.stage ≤ cA.stage) (αB : cA.stage < B)
    (BP : B ≤ P) (gB : EnxLimit.Grid B k) :
    ∃ (γ : OmegaBase) (Z : ℚ) (s : ℕ), cB.stage ≤ γ.val ∧ γ.val ≤ cA.stage ∧
      S3Project.Projection γ cA.stage s Z ∧ Z ≤ B ∧ EnxLimit.Grid Z k ∧
      s ≤ cB.p + (if 0 < cB.i then 1 else 0) ∧ s + S3Core.clock k cB.p cB.i ≤ k + 1 := by
  let β : OmegaBase := ⟨cB.stage, cB.lag.1, cB.lag.2.1⟩
  have fα : IsFusible cA.stage := cA.lag.1
  have gα : EnxLimit.Grid cA.stage k := by
    obtain ⟨e, le⟩ := StrictCharts.least_exists fα
    have d := cA.depth e le
    unfold S3Core.clock at d
    exact gUp le.1 (by split_ifs at d <;> omega)
  obtain ⟨γ, Z, s, βγ, γα, first, ZB, gZ, lag, sle⟩ :=
    entry_witness ih β cB.p fα order αB BP gα gB cB.lag.2.2
  obtain ⟨s', N, pr, -⟩ := S3Project.projection ih γ fα γα first.1 (ZB.trans BP) first.2.1
  have hN : N = Z := pr.2.1.unique first
  have hs : s' = s := pr.1.unique lag
  subst hN
  subst hs
  refine ⟨γ, N, s', βγ, γα, pr, ZB, gZ, sle, ?_⟩
  have pk := cB.lag_le
  unfold S3Core.clock
  split_ifs at sle ⊢ <;> omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.prefix_cases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.grid_double
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.grid_half
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.ref_aff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.entry_witness
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrywitness.entry_core
