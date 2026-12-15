module

public import Fusible.PureMonoProof

@[expose] public section

/-!
# `OperandTable`, GATE family proved; RUN family a named premise

Notation: `F₀ = 2P-1-L = [w,K]`, `F = F₀ - u(k)`, `k = h(L)+1`; the pair `(d_F, i_F)` of the table.

GATE (`w = G = C-1`, `B = h(G)`, `m = m(G) = 2^-(B+1)`), all proved here:
* `K = 1`: `F = C - u(k) < C` (`gate_one_lt`), so no `GRRow` exists (`F ≥ C` fails).
* `K ≥ 2`, write `K = a+2`. `F ≥ C` forces `k = B+2+b` (`gate_k_ge`). Then
  `F = S(G)+1 - m(u(a)+u(b))/2` lies in the strip of base `G` at index `n = min a b`, and one map gives
  `T F = C - m·u(max a b) = D_{B+1+max a b} = D_{max(k, B+K)-1}` below `C`: `d_F = 1`, `i_F` as tabled.

RUN (`w = Z(G)`): the successor-run walk of the table (several maps through the strips of the run
`S^i(G)`, LIM `h(Z G) = B+1`) is the named premise `OperandTableRun` (RUN rows).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- RUN rows (both `K = 1` and `K ≥ 2`): the operand drops at `D_{i_F}` after `d_F` maps. -/
def OperandTableRun : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K true →
  DropC C F (opClock C L K true) (Dp C (opIdx C L K true))

/-- GATE, `K ≥ 2`: `F ≥ C` forces `h(L)+1 ≥ B+2`. -/
theorem gate_k_ge {C : ℕ} {F L : ℚ} (a : ℕ)
    (cell : F + 1 / 2 ^ (hmax L + 1) = cellPt (cbase C false) (a + 2)) (FC : (C : ℚ) ≤ F) :
    hmax ((C : ℚ) - 1) + 2 ≤ hmax L + 1 := by
  simp only [cellPt, cbase, S, gapOf] at cell
  by_contra h
  push Not at h
  have h1 : (2 : ℚ) ^ (hmax L + 1) ≤ 2 ^ (hmax ((C : ℚ) - 1) + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := one_div_le_one_div_of_le (by positivity) h1
  have h3 : (0 : ℚ) < 1 / 2 ^ (hmax ((C : ℚ) - 1) + (a + 2)) := by positivity
  linarith

/-- **`OperandTable`, GATE family** (GATE rows), proved. -/
theorem operandTable_gate {C : ℕ} {P v F g : ℚ} {n : ℕ} {L : ℚ} {K : ℕ}
    (row : GRRow C P v F g n L K false) :
    DropC C F (opClock C L K false) (Dp C (opIdx C L K false)) := by
  have hC1 : 1 ≤ C := by have := row.C3; omega
  have FC := row.FC
  have cell := row.cell
  rcases Nat.lt_or_ge K 2 with hK | hK
  · have K1 : K = 1 := by have := row.K1; omega
    subst K1
    exact absurd FC (not_le.mpr (gate_one_lt cell))
  obtain ⟨a, rfl⟩ : ∃ a, K = a + 2 := ⟨K - 2, by omega⟩
  have hk := gate_k_ge a cell FC
  have hGf : IsFusible ((C : ℚ) - 1) := by
    have := natCast_fusible (C - 1)
    rw [Nat.cast_sub hC1] at this
    push_cast at this
    exact this
  obtain ⟨b, hb⟩ : ∃ b, hmax L + 1 = hmax ((C : ℚ) - 1) + 2 + b :=
    ⟨hmax L + 1 - (hmax ((C : ℚ) - 1) + 2), by omega⟩
  simp only [opClock, opIdx, Bh, if_neg (show a + 2 ≠ 1 by omega)]
  simp only [cellPt, cbase, S] at cell
  rw [hb] at cell
  set G : ℚ := (C : ℚ) - 1 with hG
  set B := hmax G with hB
  set m : ℚ := gapOf G with hm
  have hm' : m = 1 / 2 ^ (B + 1) := rfl
  have mpos : 0 < m := gapOf_pos G
  set ra : ℚ := 1 / 2 ^ a with hra
  set rb : ℚ := 1 / 2 ^ b with hrb
  have rapos : 0 < ra := by positivity
  have rbpos : 0 < rb := by positivity
  have ea : (1 : ℚ) / 2 ^ (B + (a + 2)) = m * ra / 2 := by rw [hm', hra]; ring
  have eb : (1 : ℚ) / 2 ^ (B + 2 + b) = m * rb / 2 := by rw [hm', hrb]; ring
  rw [ea, eb] at cell
  have hF : F = G + m + 1 - m * ra / 2 - m * rb / 2 := by linarith
  -- the strip of base `G`, index `min a b`, and the one map
  have strip : ∀ c : ℕ, (1 : ℚ) / 2 ^ c * m ≥ m * ra / 2 + m * rb / 2 →
      m * ra / 2 + m * rb / 2 > 1 / 2 ^ c * m / 2 →
      InIv G (G + gapOf G) F c := by
    intro c h1 h2
    refine ⟨hGf, (succ_eq hGf).1, by have := gapOf_pos G; linarith,
      fun z hz hmem => (succ_eq hGf).2 z hz hmem, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have e : G + gapOf G + 1 - (G + gapOf G - G) / 2 ^ c = G + m + 1 - 1 / 2 ^ c * m := by
        rw [← hm]; ring
      rw [e, hF]; linarith
    · have e : G + gapOf G + 1 - (G + gapOf G - G) / 2 ^ (c + 1) =
          G + m + 1 - 1 / 2 ^ c * m / 2 := by rw [← hm]; ring
      rw [e, hF]; linarith
  have Tval : ∀ c : ℕ, InIv G (G + gapOf G) F c →
      T F = G + 1 - m * ra - m * rb + 1 / 2 ^ c * m := by
    intro c iv
    rw [T_eq iv, partner, hF, ← hm]
    ring
  have dplt : ∀ j, Dp C j < (C : ℚ) := fun j => by
    unfold Dp
    have : (0 : ℚ) < 1 / 2 ^ j := by positivity
    linarith
  have drop : ∀ z, T F = z → z < (C : ℚ) → DropC (C : ℚ) F 1 z := by
    intro z hz hlt
    rw [← hz] at hlt ⊢
    exact DropC.step FC (DropC.here hlt)
  rcases le_total a b with hab | hab
  · have rle : rb ≤ ra := by
      rw [hra, hrb]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
    have iv : InIv G (G + gapOf G) F a := by
      apply strip a
      · rw [← hra]; nlinarith [mul_le_mul_of_nonneg_left rle mpos.le]
      · rw [← hra]; nlinarith [mul_pos mpos rbpos]
    have hidx : max (hmax L + 1) (B + (a + 2)) - 1 = B + 1 + b := by
      rw [hb, max_eq_left (by omega)]; omega
    rw [hidx]
    apply drop _ _ (dplt _)
    rw [Tval a iv, ← hra]
    unfold Dp
    have e : (1 : ℚ) / 2 ^ (B + 1 + b) = m * rb := by rw [hm', hrb]; ring
    rw [e, hG]; ring
  · have rle : ra ≤ rb := by
      rw [hra, hrb]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
    have iv : InIv G (G + gapOf G) F b := by
      apply strip b
      · rw [← hrb]; nlinarith [mul_le_mul_of_nonneg_left rle mpos.le]
      · rw [← hrb]; nlinarith [mul_pos mpos rapos]
    have hidx : max (hmax L + 1) (B + (a + 2)) - 1 = B + 1 + a := by
      rw [hb, max_eq_right (by omega)]; omega
    rw [hidx]
    apply drop _ _ (dplt _)
    rw [Tval b iv, ← hrb]
    unfold Dp
    have e : (1 : ℚ) / 2 ^ (B + 1 + a) = m * ra := by rw [hm', hra]; ring
    rw [e, hG]; ring

/-- `OperandTable` from its RUN family (GATE family proved). -/
theorem operandTable_of_run (hr : OperandTableRun) : OperandTable := by
  intro C P v F g n L K run row
  cases run with
  | false => exact operandTable_gate row
  | true => exact hr C P v F g n L K row

/-- `Item3` from the remaining step premises: `PureMono` proved, `OperandTable` reduced to its RUN rows. -/
theorem item3_of_steps_pm_ot (otr : OperandTableRun) (cg : ClockGate) (cr : ClockRun)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) : Item3 :=
  item3_of_steps_pm (operandTable_of_run otr) cg cr r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.operandTable_gate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.operandTable_of_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_pm_ot
