module

public import Fusible.EveryBand

@[expose] public section

/-!
# Deriving `Item3` from the GATE/RUN cases and the operand table
This file proves

  `item3_of_steps : OperandTable → PureMono → ClockGate → ClockRun → GradeRun1 →
                    GradeMidGrid → GradeMidDirect → GradeMidCross → GradeTail → Item3`

Each premise is one step (table below); every other step is proved here:
* GATE at index one is empty on the `Item3` domain: there `F = C - 2^-(h(L)+1) < C` (`gate_one_lt`),
  so GATE is not needed for `Item3` (it pays the `F < C` rows of Item 1);
* the parent's first drop is one map longer than the reference's (`dropC_step_inv`, `T P = ref P v n`);
* the grade/clock/table arithmetic that turns a certified pure grade into the strict two-coordinate race
  ("a certified pure grade at least `i_F` suffices"), `race_of_graded`;
* the case split over the family, `K = 1`, `2 ≤ K < K₀` with its three bit-move branches, and `K ≥ K₀`
  (`graded_of_steps`).

| Premise | Step |
|---|---|
| `OperandTable` | operand table: `F` drops at `D_{i_F}` after `d_F` maps |
| `PureMono` | pure monotonicity `h(D_i) ≤ h(D_j)`, `i ≤ j` |
| `ClockGate` | GATE reference clock `d_r > 1` |
| `ClockRun` | (3) For a RUN reference landing at `D_j`, `d_r ≥ 2` and `j + 2 ≤ d_r + B` |
| `GradeRun1` | RUN (strict crossing from the smaller GATE seed `C ~ L`) |
| `GradeMidGrid` | `2 ≤ K < K₀`, `ν(Q) = t` (preceding parent) |
| `GradeMidDirect` | `2 ≤ K < K₀`, `ν(Q) < t`, `A₁ = ν(Q)` (direct word order) |
| `GradeMidCross` | `2 ≤ K < K₀`, `ν(Q) < t`, `A₁ = h(w)+2 > ν(Q)` (weak crossing lemma, `a = 0`) |
| `GradeTail` | `K ≥ K₀` (preceding index, every anchor) |

Notation : `G = C-1`, `B = h(G)`, cell base `w = G` (GATE) or `Z G` (RUN), `k = h(L)+1`,
`t = h(w)+K+1`, `e = ν((L+S w)/2)`, `K₀ = max 2 (e - h w)`, `Q = ⌊P⌋_t`, `A₁ = max (ν Q) (h w + 2)`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-! ## Notation -/

/-- The pure landing `D_j = C - 2^-j`. -/
def Dp (C j : ℕ) : ℚ := (C : ℚ) - 1 / 2 ^ j

/-- Dyadic exponent `ν(x)`: the exponent of the denominator (a power of two for a dyadic). -/
def nu2 (x : ℚ) : ℕ := Nat.log 2 x.den

/-- The floor of `x` on the `2^-t` grid, `⌊x⌋_t`. -/
def gridFloor (x : ℚ) (t : ℕ) : ℚ := (⌊x * 2 ^ t⌋ : ℚ) / 2 ^ t

/-- The operand's cell base `w`: `G = C - 1` for GATE (`false`), `Z G` for RUN (`true`). -/
def cbase (C : ℕ) : Bool → ℚ
  | false => (C : ℚ) - 1
  | true => Z ((C : ℚ) - 1)

/-- `B = h(G)`. -/
def Bh (C : ℕ) : ℕ := hmax ((C : ℚ) - 1)

/-- operand table, pure index `i_F` (`k = h(L)+1`). -/
def opIdx (C : ℕ) (L : ℚ) (K : ℕ) : Bool → ℕ
  | false => if K = 1 then hmax L + 1 else max (hmax L + 1) (Bh C + K) - 1
  | true => if K = 1 then hmax L + 2 else max (hmax L + 1) (Bh C + 1 + K)

/-- operand table, clock `d_F`. -/
def opClock (C : ℕ) (L : ℚ) (K : ℕ) : Bool → ℕ
  | false => if K = 1 then 0 else 1
  | true => if K = 1 then hmax L + 2 - Bh C else max (hmax L + 1) (Bh C + 1 + K) + 1 - Bh C

/-- `t = h(w) + K + 1`. -/
def tExp (C K : ℕ) (run : Bool) : ℕ := hmax (cbase C run) + K + 1

/-- `K₀ = max 2 (ν((L + S w)/2) - h(w))`. -/
def K0 (C : ℕ) (L : ℚ) (run : Bool) : ℕ :=
  max 2 (nu2 ((L + S (cbase C run)) / 2) - hmax (cbase C run))

/-- `s = ν(Q)`, `Q = ⌊P⌋_t`. -/
def sExp (C : ℕ) (P : ℚ) (K : ℕ) (run : Bool) : ℕ := nu2 (gridFloor P (tExp C K run))

/-- `A₁ = max(s, h(w)+2)`. -/
def A1 (C : ℕ) (P : ℚ) (K : ℕ) (run : Bool) : ℕ := max (sExp C P K run) (hmax (cbase C run) + 2)

/-- An `Item3` row with its GATE/RUN witness: anchor `L`, index `K`, family `run`. -/
structure GRRow (C : ℕ) (P v F g : ℚ) (n : ℕ) (L : ℚ) (K : ℕ) (run : Bool) : Prop where
  input : InputN C P v F g n
  ih : IH P
  FC : (C : ℚ) ≤ F
  fusL : IsFusible L
  gL : g = S L
  CL : (C : ℚ) ≤ L
  K1 : 1 ≤ K
  cell : F + 1 / 2 ^ (hmax L + 1) = cellPt (cbase C run) K

/-- A certified pure grade meeting the table: the parent's first drop below `C` is the pure landing
`D_j` with `j ≥ i_F`. -/
def Graded (C : ℕ) (P L : ℚ) (K : ℕ) (run : Bool) : Prop :=
  ∃ j d, opIdx C L K run ≤ j ∧ DropC C P d (Dp C j)

/-! ## Premises of item3_of_steps -/

/-- the operand drops at `D_{i_F}` after exactly `d_F` maps. -/
def OperandTable : Prop := ∀ (C : ℕ) P v F g n L K run, GRRow C P v F g n L K run →
  DropC C F (opClock C L K run) (Dp C (opIdx C L K run))

/-- Pure monotonicity at every cut `C ≥ 3`. -/
def PureMono : Prop := ∀ C : ℕ, 3 ≤ C → ∀ i j : ℕ, i ≤ j → hmax (Dp C i) ≤ hmax (Dp C j)

/-- on a GATE row the reference takes at least two maps to drop. -/
def ClockGate : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K false →
  ∀ d z, DropC C (ref P v n) d z → 2 ≤ d

/-- (3): on a RUN row a reference landing at `D_j` takes at least `max 2 (j - B + 2)` maps. -/
def ClockRun : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K true →
  ∀ d j, DropC C (ref P v n) d (Dp C j) → 2 ≤ d ∧ j + 2 ≤ d + Bh C

/-- RUN: grade at least `k + 1` at index one. -/
def GradeRun1 : Prop := ∀ (C : ℕ) P v F g n L, GRRow C P v F g n L 1 true → Graded C P L 1 true

/-- The grid case requires a certified grade when `2 ≤ K < K₀` and `ν(Q) = t`. -/
def GradeMidGrid : Prop := ∀ (C : ℕ) P v F g n L K run, GRRow C P v F g n L K run →
  2 ≤ K → K < K0 C L run → sExp C P K run = tExp C K run → Graded C P L K run

/--`2 ≤ K < K₀`, `ν(Q) < t`, `A₁ = ν(Q)`: anchor bit move, then `W(V) ≤ W(P)` directly. -/
def GradeMidDirect : Prop := ∀ (C : ℕ) P v F g n L K run, GRRow C P v F g n L K run →
  2 ≤ K → K < K0 C L run → sExp C P K run ≠ tExp C K run → A1 C P K run = sExp C P K run →
  Graded C P L K run

/--`2 ≤ K < K₀`, `ν(Q) < t`, `A₁ = h(w)+2 > ν(Q)`: anchor bit move, then the weak crossing
lemma (`a = 0`). Includes both tower endpoint cancellations (`δ = 0`). -/
def GradeMidCross : Prop := ∀ (C : ℕ) P v F g n L K run, GRRow C P v F g n L K run →
  2 ≤ K → K < K0 C L run → sExp C P K run ≠ tExp C K run → A1 C P K run ≠ sExp C P K run →
  Graded C P L K run

/-- every index `K ≥ K₀` (the preceding parent is word-ordered below `P`). -/
def GradeTail : Prop := ∀ (C : ℕ) P v F g n L K run, GRRow C P v F g n L K run →
  K0 C L run ≤ K → Graded C P L K run

/-! ## Proved steps -/

/-- GATE at index one has `F = C - 2^-(h(L)+1) < C`: it is outside `Item3`. -/
theorem gate_one_lt {C : ℕ} {F L : ℚ}
    (h : F + 1 / 2 ^ (hmax L + 1) = cellPt (cbase C false) 1) : F < C := by
  have e : cellPt (cbase C false) 1 = C := by
    simp only [cbase, cellPt, S, gapOf]
    ring
  have : (0:ℚ) < 1 / 2 ^ (hmax L + 1) := by positivity
  linarith

/-- A first drop from a point `≥ C` starts with one canonical map. -/
theorem dropC_step_inv {C t z : ℚ} {d : ℕ} (h : DropC C t d z) (ht : C ≤ t) :
    ∃ d', d = d' + 1 ∧ DropC C (T t) d' z := by
  cases h with
  | here lt => exact absurd ht (not_le.mpr lt)
  | step _ rest => exact ⟨_, rfl, rest⟩

theorem GRRow.P_ge {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : (C : ℚ) ≤ P := by
  have hv := row.input.split.value
  have gl : L ≤ g := by rw [row.gL]; show L ≤ L + gapOf L; linarith [gapOf_pos L]
  have := row.FC
  have := row.CL
  linarith

theorem GRRow.C3 {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : 3 ≤ C := by
  have h1 := row.input.band
  have h2 := row.input.cut.2
  have h3 : (2:ℚ) < C := by linarith
  have h4 : 2 < C := by exact_mod_cast h3
  omega

/-- assembly: a certified grade meeting the table, the two clock bounds, the operand table and
pure monotonicity give the strict race of the reference against the operand. -/
theorem race_of_graded (ot : OperandTable) (pm : PureMono) (cg : ClockGate) (cr : ClockRun)
    {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (gr : Graded C P L K run) : StrictRace C (ref P v n) F := by
  obtain ⟨j, d, hj, hd⟩ := gr
  obtain ⟨d', rfl, hr0⟩ := dropC_step_inv hd row.P_ge
  have hr : DropC C (ref P v n) d' (Dp C j) := by
    have e : T P = ref P v n := T_eq row.input.iv
    rw [e] at hr0
    exact hr0
  have hF := ot C P v F g n L K run row
  have mono := pm C row.C3 _ _ hj
  have lt : opClock C L K run < d' := by
    cases run with
    | false =>
      have h2 := cg C P v F g n L K row d' _ hr
      simp only [opClock]
      split_ifs <;> omega
    | true =>
      obtain ⟨h2, hjB⟩ := cr C P v F g n L K row d' j hr
      simp only [opClock, opIdx] at hj ⊢
      split_ifs at hj ⊢ <;> omega
  exact ⟨d', Dp C j, opClock C L K run, Dp C (opIdx C L K run), hr, hF, lt.le, mono, Or.inl lt⟩

/-- the case split: family, `K = 1`, `2 ≤ K < K₀` (three branches), `K ≥ K₀`. -/
theorem graded_of_steps (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect)
    (mc : GradeMidCross) (tl : GradeTail)
    {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : Graded C P L K run := by
  by_cases hK : K = 1
  · subst hK
    cases run with
    | false => exact absurd row.FC (not_le.mpr (gate_one_lt row.cell))
    | true => exact r1 C P v F g n L row
  · have K2 : 2 ≤ K := by have := row.K1; omega
    by_cases h0 : K < K0 C L run
    · by_cases hs : sExp C P K run = tExp C K run
      · exact mg C P v F g n L K run row K2 h0 hs
      · by_cases ha : A1 C P K run = sExp C P K run
        · exact md C P v F g n L K run row K2 h0 hs ha
        · exact mc C P v F g n L K run row K2 h0 hs ha
    · exact tl C P v F g n L K run row (not_lt.mp h0)

/-- Derive Item3 from the named steps. -/
theorem item3_of_steps (ot : OperandTable) (pm : PureMono) (cg : ClockGate) (cr : ClockRun)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) : Item3 := by
  intro C P v F g n input ih FC gr
  obtain ⟨L, K, fL, gL, CL, K1, hc⟩ := gr
  have key : ∃ run, F + 1 / 2 ^ (hmax L + 1) = cellPt (cbase C run) K := by
    rcases hc with h | h
    · exact ⟨false, by simp only [cbase]; exact h⟩
    · exact ⟨true, by simp only [cbase]; exact h⟩
  obtain ⟨run, hrun⟩ := key
  have row : GRRow C P v F g n L K run := ⟨input, ih, FC, fL, gL, CL, K1, hrun⟩
  exact race_of_graded ot pm cg cr row (graded_of_steps r1 mg md mc tl row)

/-- The every-band theorem with `Item3` replaced by its named steps. -/
theorem conj_7_1_everyband_steps (i1 : Item1) (i2 : Item2) (i4 : Item4) (ib : IntBase)
    (ot : OperandTable) (pm : PureMono) (cg : ClockGate) (cr : ClockRun)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_7_1_everyband i1 i2 (item3_of_steps ot pm cg cr r1 mg md mc tl) i4 ib iv hq

end

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.gate_one_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.dropC_step_inv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.race_of_graded
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_steps
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_everyband_steps
