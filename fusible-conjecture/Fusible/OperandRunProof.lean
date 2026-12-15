module

public import Fusible.OperandTableGate

@[expose] public section

/-!
# `OperandTableRun` (RUN rows) from one named height premise

 RUN (`w = Z(G)`, `G = C-1`, `B = h(G)`, `m = m(G) = 2^-(B+1)`, `k = h(L)+1`), steps proved here:
1. LIM `h(Z G) = B+1` (`hZ_run`): `G` is a limit (`Theorem6.add_one_limit`), then `SE1.lim_full`.
2. The successor run `S^j(G) = G + 2m - 2m/2^j`, `h(S^j G) = B+j` (`runPt_facts`).
3. One map in the strip of a fusible `y` (`T_cellR`): `T([y,·] at index n) = y + 1 - m(y)/2^n`, i.e.
   `[S^{j+1} G, I] ↦ [S^j G, I+1]` and the gate drop `[G, I] ↦ D_{B+I}`.
4. Iterated along the run (`run_drop`): `[S^j G, n+1]` drops at `D_{B+1+n+j}` after `j+1` maps.
5. RUN `K = 1`: `F = [S^{k-B} G, 1]` (`F ≥ C` forces `k ≥ B`): table `(k-B+1, k+1)`.
6. RUN `K ≥ 2`: `F` lies in the strip of `Z G` at index `min(k, B+1+K) - B - 3`, one map gives
   `T F = [S^{M-1-B} G, 1]`, `M = max(k, B+1+K)`, then step 4: table `(M-B+1, M)`.

Step 6 needs `F` inside the strip of `Z G`, i.e. `k ≥ B+3`. This is the one named premise
`RunAnchorHeight`. Without it the table fails: `k = B+2` lands at `D_{B+K+2}`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- On a RUN row with `K ≥ 2` the anchor has `h(L) ≥ h(C-1) + 2`
(only the lower bound `B+2` is needed). -/
def RunAnchorHeight : Prop := ∀ (C : ℕ) P v F g n L K, GRRow C P v F g n L K true → 2 ≤ K →
  hmax ((C : ℚ) - 1) + 2 ≤ hmax L

/-- Strip membership of `q` at index `nn` over a fusible `x` from the two window inequalities. -/
theorem iv_of {x q : ℚ} (hx : IsFusible x) (nn : ℕ)
    (h1 : x + gapOf x + 1 - gapOf x / 2 ^ nn ≤ q)
    (h2 : q < x + gapOf x + 1 - gapOf x / 2 ^ (nn + 1)) :
    InIv x (x + gapOf x) q nn := by
  have e : x + gapOf x - x = gapOf x := by ring
  refine ⟨hx, (succ_eq hx).1, by linarith [gapOf_pos x],
    fun z hz hmem => (succ_eq hx).2 z hz hmem, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · rw [e]; exact h1
  · rw [e]; exact h2

/-- The canonical map on a strip of a fusible `x`. -/
theorem T_of {x q : ℚ} {nn : ℕ} (iv : InIv x (x + gapOf x) q nn) :
    T q = 2 * q - 1 - x - (2 - 1 / 2 ^ nn) * gapOf x := by
  rw [T_eq iv, partner]; ring

/-- The strip point `[y, n+1] = S(y) + 1 - m(y)/2^n` (left end of the strip of `y` at index `n`). -/
def cellR (y : ℚ) (n : ℕ) : ℚ := y + gapOf y + 1 - gapOf y / 2 ^ n

/-- Step 3: one map from the left end of a strip. -/
theorem T_cellR {y : ℚ} (hy : IsFusible y) (n : ℕ) : T (cellR y n) = y + 1 - gapOf y / 2 ^ n := by
  have g0 := gapOf_pos y
  have hp : 0 < gapOf y / 2 ^ n := by positivity
  have hh : gapOf y / 2 ^ (n + 1) = gapOf y / 2 ^ n / 2 := by ring
  have iv : InIv y (y + gapOf y) (cellR y n) n := by
    apply iv_of hy n
    · unfold cellR; exact le_refl _
    · unfold cellR; rw [hh]; linarith
  rw [T_of iv]; unfold cellR; ring

/-- The successor run `S^j(x)`. -/
def runPt (x : ℚ) : ℕ → ℚ
  | 0 => x
  | j + 1 => runPt x j + gapOf (runPt x j)

/-- Step 2: `S^j(x)` is fusible, `h(S^j x) = h(x) + j`, `S^j x = x + 2m - 2m/2^j`. -/
theorem runPt_facts {x : ℚ} (hx : IsFusible x) : ∀ j : ℕ, IsFusible (runPt x j) ∧
    hmax (runPt x j) = hmax x + j ∧ runPt x j = x + 2 * gapOf x - 2 * gapOf x / 2 ^ j
  | 0 => ⟨hx, rfl, by simp [runPt]⟩
  | j + 1 => by
    obtain ⟨f, h, e⟩ := runPt_facts hx j
    have gj : gapOf (runPt x j) = gapOf x / 2 ^ j := SE1.gap_pow j h
    refine ⟨(succ_eq f).1, ?_, ?_⟩
    · show hmax (runPt x j + 1 / 2 ^ (hmax (runPt x j) + 1)) = _
      have := hmax_succ f
      omega
    · show runPt x j + gapOf (runPt x j) = _
      rw [gj, e]; ring

/-- Step 4: along the run of `G = C-1`, `[S^j G, n+1]` drops at `D_{B+1+n+j}` after `j+1` maps. -/
theorem run_drop {C : ℕ} {G : ℚ} (hG : G = (C : ℚ) - 1) (hGf : IsFusible G) :
    ∀ j n : ℕ, DropC (C : ℚ) (cellR (runPt G j) n) (j + 1) (Dp C (hmax G + 1 + n + j)) := by
  have g0 := gapOf_pos G
  intro j
  induction j with
  | zero =>
    intro n
    have hT : T (cellR (runPt G 0) n) = Dp C (hmax G + 1 + n + 0) := by
      show T (cellR G n) = _
      rw [T_cellR hGf n]; unfold Dp gapOf; rw [hG]; ring
    have hle : (C : ℚ) ≤ cellR (runPt G 0) n := by
      show (C : ℚ) ≤ cellR G n
      unfold cellR
      have : gapOf G / 2 ^ n ≤ gapOf G := div_le_self g0.le (one_le_pow₀ (by norm_num))
      linarith
    apply DropC.step hle
    rw [hT]
    apply DropC.here
    unfold Dp
    have : (0 : ℚ) < 1 / 2 ^ (hmax G + 1 + n + 0) := by positivity
    linarith
  | succ j ih =>
    intro n
    obtain ⟨f, h, e⟩ := runPt_facts hGf j
    obtain ⟨f1, h1, e1⟩ := runPt_facts hGf (j + 1)
    have gS : gapOf (runPt G (j + 1)) = gapOf (runPt G j) / 2 :=
      SE1.gap_half (y := runPt G j) (z := runPt G (j + 1)) (by omega)
    have hT : T (cellR (runPt G (j + 1)) n) = cellR (runPt G j) (n + 1) := by
      rw [T_cellR f1 n, gS]
      show runPt G j + gapOf (runPt G j) + 1 - gapOf (runPt G j) / 2 / 2 ^ n = _
      unfold cellR; ring
    have hle : (C : ℚ) ≤ cellR (runPt G (j + 1)) n := by
      unfold cellR
      have gp := gapOf_pos (runPt G (j + 1))
      have a1 : gapOf (runPt G (j + 1)) / 2 ^ n ≤ gapOf (runPt G (j + 1)) :=
        div_le_self gp.le (one_le_pow₀ (by norm_num))
      have a2 : 2 * gapOf G / 2 ^ (j + 1) ≤ 2 * gapOf G :=
        div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      linarith [e1, hG]
    apply DropC.step hle
    rw [hT, show hmax G + 1 + n + (j + 1) = hmax G + 1 + (n + 1) + j by omega]
    exact ih (n + 1)

/-- Step 1 (LIM): `h(Z G) = B + 1` for the integer `G = C - 1 ≥ 2`. -/
theorem hZ_run {C : ℕ} (hC : 3 ≤ C) {G : ℚ} (hG : G = (C : ℚ) - 1) :
    hmax (G + 2 * gapOf G) = hmax G + 1 := by
  have h2 : IsFusible ((C : ℚ) - 2) := by
    have := natCast_fusible (C - 2)
    rw [Nat.cast_sub (by omega : 2 ≤ C)] at this
    push_cast at this
    exact this
  have L := Theorem6.add_one_limit h2
  rw [show (C : ℚ) - 2 + 1 = G by rw [hG]; ring] at L
  exact SE1.lim_full L.1 L.2.1 L.2.2

/-- **`OperandTableRun` from `RunAnchorHeight`** (RUN rows, steps 1-6 above). -/
theorem operandTableRun_of_anchor (rah : RunAnchorHeight) : OperandTableRun := by
  intro C P v F g n L K row
  have hC3 := row.C3
  have hC1 : 1 ≤ C := by omega
  have FC := row.FC
  have cell := row.cell
  have rahK := rah C P v F g n L K row
  simp only [cellPt, cbase, S, Z] at cell
  simp only [opClock, opIdx, Bh]
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = (C : ℚ) - 1 := ⟨_, rfl⟩
  rw [← hG] at cell rahK ⊢
  have hGf : IsFusible G := by
    have := natCast_fusible (C - 1)
    rw [Nat.cast_sub hC1] at this
    push_cast at this
    rw [hG]; exact this
  have hlim := hZ_run hC3 hG
  obtain ⟨B, hB⟩ : ∃ B, B = hmax G := ⟨_, rfl⟩
  rw [← hB] at hlim rahK ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = gapOf G := ⟨_, rfl⟩
  have hm' : m = 1 / 2 ^ (B + 1) := by subst hm; subst hB; rfl
  have mpos : 0 < m := by rw [hm]; exact gapOf_pos G
  have gZ : gapOf (G + 2 * gapOf G) = m / 2 := by
    rw [SE1.gap_half (y := G) (z := G + 2 * gapOf G) (by omega), hm]
  rw [hlim, gZ, ← hm] at cell
  have hZf : IsFusible (G + 2 * m) := by
    have := runlim hGf
    rw [show (1 : ℚ) / 2 ^ hmax G = 2 * m by rw [hm']; rw [← hB]; ring] at this
    exact this
  have gZ' : gapOf (G + 2 * m) = m / 2 := by subst hm; exact gZ
  rcases Nat.lt_or_ge K 2 with hK | hK
  · -- RUN, K = 1: F = [S^{k-B} G, 1]
    have K1 : K = 1 := by have := row.K1; omega
    subst K1
    simp only [if_pos (rfl : (1 : ℕ) = 1)]
    have e2 : (1 : ℚ) / 2 ^ (B + 1 + 1) = m / 2 := by rw [hm']; ring
    rw [e2] at cell
    have hkB : B ≤ hmax L + 1 := by
      by_contra hc
      push Not at hc
      have p1 : (2 : ℚ) ^ (hmax L + 1) ≤ 2 ^ (B - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have p2 := one_div_le_one_div_of_le (by positivity) p1
      have p3 : (1 : ℚ) / 2 ^ (B - 1) = 4 * m := by
        rw [hm', show B + 1 = (B - 1) + 2 by omega, pow_add]; ring
      have : F < (C : ℚ) := by linarith
      exact absurd FC (not_le.mpr this)
    obtain ⟨j, hj⟩ : ∃ j, hmax L + 1 = B + j := ⟨hmax L + 1 - B, by omega⟩
    obtain ⟨-, -, er⟩ := runPt_facts hGf j
    have hF : F = cellR (runPt G j) 0 := by
      unfold cellR
      rw [pow_zero, div_one, er, ← hm]
      have e3 : (1 : ℚ) / 2 ^ (hmax L + 1) = 2 * m / 2 ^ j := by rw [hj, hm']; ring
      rw [e3] at cell
      linarith
    rw [hF, show hmax L + 2 - B = j + 1 by omega, show hmax L + 2 = B + 1 + 0 + j by omega, hB]
    exact run_drop hG hGf j 0
  · -- RUN, K ≥ 2: one map in the strip of Z G, then the run
    obtain ⟨a, rfl⟩ : ∃ a, K = a + 2 := ⟨K - 2, by omega⟩
    have hk := rahK hK
    simp only [if_neg (show a + 2 ≠ 1 by omega)]
    obtain ⟨c, hc⟩ : ∃ c, hmax L + 1 = B + 3 + c := ⟨hmax L + 1 - (B + 3), by omega⟩
    rw [hc]
    rw [hc] at cell
    set ra : ℚ := 1 / 2 ^ a with hra
    set rc : ℚ := 1 / 2 ^ c with hrc
    have rapos : 0 < ra := by positivity
    have rcpos : 0 < rc := by positivity
    have ea : (1 : ℚ) / 2 ^ (B + 1 + (a + 2)) = m / 4 * ra := by rw [hm', hra]; ring
    have ec : (1 : ℚ) / 2 ^ (B + 3 + c) = m / 4 * rc := by rw [hm', hrc]; ring
    rw [ea, ec] at cell
    have hF : F = G + 2 * m + m / 2 + 1 - m / 4 * ra - m / 4 * rc := by linarith
    have land : ∀ t : ℕ, T F = G + 2 * m + 1 - 2 * m / 2 ^ (t + 2) →
        DropC (C : ℚ) F (t + 2 + 1 + 1) (Dp C (B + 1 + 0 + (t + 2))) := by
      intro t ht
      obtain ⟨-, -, er⟩ := runPt_facts hGf (t + 2)
      have hTF : T F = cellR (runPt G (t + 2)) 0 := by
        unfold cellR; rw [er, ht, ← hm]; ring
      apply DropC.step FC
      rw [hTF, hB]
      exact run_drop hG hGf (t + 2) 0
    rcases le_total c a with hca | hac
    · -- `k ≤ B+1+K`: strip index `c`, `T F = Z + 1 - 2·2^-(B+1+K)`, `M = B+1+K`
      have rle : ra ≤ rc := by
        rw [hra, hrc]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hca)
      have q1 : m / 2 / 2 ^ c = m / 2 * rc := by rw [hrc]; ring
      have q2 : m / 2 / 2 ^ (c + 1) = m / 4 * rc := by rw [hrc]; ring
      have iv : InIv (G + 2 * m) (G + 2 * m + gapOf (G + 2 * m)) F c := by
        apply iv_of hZf c
        · rw [gZ', q1, hF]; nlinarith [mul_le_mul_of_nonneg_left rle mpos.le]
        · rw [gZ', q2, hF]; nlinarith [mul_pos mpos rapos]
      have ht : T F = G + 2 * m + 1 - 2 * m / 2 ^ (a + 2) := by
        rw [T_of iv, gZ', hF, hra, hrc]; ring
      rw [show max (B + 3 + c) (B + 1 + (a + 2)) + 1 - B = a + 2 + 1 + 1 by omega,
        show max (B + 3 + c) (B + 1 + (a + 2)) = B + 1 + 0 + (a + 2) by omega]
      exact land a ht
    · -- `k ≥ B+1+K`: strip index `a`, `T F = Z + 1 - 2·2^-k`, `M = k`
      have rle : rc ≤ ra := by
        rw [hra, hrc]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hac)
      have q1 : m / 2 / 2 ^ a = m / 2 * ra := by rw [hra]; ring
      have q2 : m / 2 / 2 ^ (a + 1) = m / 4 * ra := by rw [hra]; ring
      have iv : InIv (G + 2 * m) (G + 2 * m + gapOf (G + 2 * m)) F a := by
        apply iv_of hZf a
        · rw [gZ', q1, hF]; nlinarith [mul_le_mul_of_nonneg_left rle mpos.le]
        · rw [gZ', q2, hF]; nlinarith [mul_pos mpos rcpos]
      have ht : T F = G + 2 * m + 1 - 2 * m / 2 ^ (c + 2) := by
        rw [T_of iv, gZ', hF, hra, hrc]; ring
      rw [show max (B + 3 + c) (B + 1 + (a + 2)) + 1 - B = c + 2 + 1 + 1 by omega,
        show max (B + 3 + c) (B + 1 + (a + 2)) = B + 1 + 0 + (c + 2) by omega]
      exact land c ht

/-- `Item3` from the seven remaining step premises and `RunAnchorHeight`
(`PureMono` proved, `OperandTable` GATE proved, RUN reduced to `RunAnchorHeight`). -/
theorem item3_of_steps_run (rah : RunAnchorHeight) (cg : ClockGate) (cr : ClockRun)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) : Item3 :=
  item3_of_steps_pm_ot (operandTableRun_of_anchor rah) cg cr r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.run_drop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.hZ_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.operandTableRun_of_anchor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_run
