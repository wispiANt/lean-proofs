-- `LeafRhoPos`: `LeafHeadParts`'s open input `RhoSidePos` (the ρ > 0 branch at a positive
-- lag).
module

public import Fusible.LeafHeadParts
public import Fusible.LeafLargerWitness
public import Fusible.LeafRectLag

@[expose] public section

/-! **RhoSide at a positive lag.** At carry one with no runs, `Y = v`, `λ = 0` (A = a+1) and lag
`s ≥ 1`, the frame has `ρ = B − N = 2·gap v` (`head_disp`). The argument moves to the lag coordinates
`x = T^s a`, `y' = (x+b+1)/2` and transports projections and ranks back along `T^s`. Here the
transport is one induction over the charts of T, in the style of `lag_iff_of_no_witness`
(`transport`):

* a lies in a window of base `u ≥ b`; its upper edge is a stage-b bottom, so the first stage-b
  point N above a is at most that edge.
* **N strictly inside.** N is interior, so the upper edge lies on N's grid and is at least
  `b_g` above N (`top_gap`, from `stripTick`). With N on grid `g = h(v)−1` and `B − N = b_{h(v)}`,
  B stays in the window too. T is affine there, stages pull back (`window_iff`), and the whole
  configuration moves one lag down.
* **N at the upper edge** is impossible. With lag at least two, the next window's upper edge is a
  stage-b point strictly below `u+1 = T(N⁻)` (the successor of the next base is at most u),
  against firstness. With lag one, `u = b` and B lies strictly inside the window `(b, n+1)`
  (here `4(B−N) ≤ N−a`, from `v ≥ Z_run a` and `h(v) ≥ h(a)+1`), whose T-image lies below
  `b+1`; but stage b starts at `b+1` (`orderedOmegaDerivative_first`).
* At lag one with N inside, `T N = b+1 < u+1`, so `u ≥ Sb` and `a ≥ Sb+1`: the lag of a at base
  Sb is s as well.

So `T^s B = b+1+2^s ρ` along `s` interior steps of B's strict chart. Hence (funding) the
chart of B has `p_B ≥ s`, and `i_B > 0` if `p_B = s` (`T^s B ≠ b+1`): `s + m_B ≤ k`. The first
positive edge of stage b (`lam_edge_lag`) gives `2^s ρ ≥ gap(b)/2`, i.e. `h(v) ≤ s+h(b)+2`.
(Eligibility) The projection of a at base Sb has lag s and lands at
`v + gap(b)/2^{s+1} ∈ (v, Z_run v]`; rank two on a would make it a limit, hence `Z_run v`, which
has no left rank two.

Main theorem: `rhoSidePos : Leaf_headparts.RhoSidePos`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open S3Project (Projection Lag First)
open Leaf_rectlag (ref_affine)
open Leaf_rectlag renaming ref_upper → ref_top
noncomputable section

/-! ## Windows -/

/-- T maps window `(v, n)` below `v + 1`. -/
theorem ref_lt_top {v q : ℚ} {n : ℕ} (h : q < Theorem6.edge v (n+1)) : ref q v n < v + 1 := by
  have := ref_affine v (Theorem6.edge v (n+1)) q n
  rw [ref_top] at this
  linarith

theorem edge_sub (v : ℚ) (n : ℕ) :
    Theorem6.edge v (n+1) - Theorem6.edge v n = gapOf v / 2 ^ (n+1) := by
  show (v + gapOf v + 1 - gapOf v / 2 ^ (n+1)) - (v + gapOf v + 1 - gapOf v / 2 ^ n)
    = gapOf v / 2 ^ (n+1)
  rw [pow_succ]
  field_simp
  ring

/-- A point strictly inside a window is not a bottom. -/
theorem not_bottom {u q : ℚ} {n : ℕ} (fu : IsFusible u) (lo : Theorem6.edge u n < q)
    (hi : q < Theorem6.edge u (n+1)) : ¬ Bottom q := by
  intro bot
  obtain ⟨v, m, fv, eq⟩ := bottom_iff.mp bot
  have h := window_labels fu lo.le hi
  have h' := window_labels fv eq.ge (eq.trans_lt (Theorem6.edge_strict v (Nat.lt_succ_self m)))
  rw [← h'.1, ← h'.2, h.1, h.2] at eq
  exact lo.ne eq.symm

/-- **The upper edge lies on the grid of an interior point** ("whose next edge is
at least … away"): an interior point of window `(u, n)` on grid m is at least `b_m` below the
window's upper edge. -/
theorem top_gap {u q : ℚ} {n m : ℕ} (fu : IsFusible u) (lo : Theorem6.edge u n < q)
    (hi : q < Theorem6.edge u (n+1)) (q2 : 2 ≤ q) (nb : ¬ Bottom q) (g : EnxLimit.Grid q m) :
    bit m ≤ Theorem6.edge u (n+1) - q := by
  have st := (StrictProof.stripTick q2 nb g).1
  obtain ⟨hb, hn⟩ := window_labels fu lo.le hi
  rw [hb, hn] at st
  have e : Theorem6.edge u (n+1) =
      u + 1 / 2 ^ (hmax u + 1) + 1 - 1 / 2 ^ (hmax u + 1 + (n+1)) := by
    show u + 1 / 2 ^ (hmax u + 1) + 1 - 1 / 2 ^ (hmax u + 1) / 2 ^ (n+1) = _
    rw [div_div, ← pow_add]
  have ge : EnxLimit.Grid (Theorem6.edge u (n+1)) m := by
    rw [e]
    exact gSub (gAdd (gAdd (Splits.gridF fu (by omega)) (gPow _ _ (by omega)))
      (ColumnWalkCore.gone m)) (gPow _ _ (by omega))
  exact bit_le_of_grid (gSub ge g) (by linarith)

/-- The first positive edge for any strict chart: `lam_edge` with the ceiling core
replaced by its strict lag. -/
theorem lam_edge_lag {y β : ℚ} {p i : ℕ} (w : StrictLag y p β i) (above : β + 1 ≤ y)
    (pos : 0 < y - 1 - β) : gapOf β / 2 ≤ y - 1 - β := by
  by_contra! hlt
  have fa : IsFusible β := w.1
  have g := gapOf_pos β
  have ww := w.2.2
  rcases Nat.eq_zero_or_pos p with p0 | pp
  · rw [p0] at ww
    have e := Leaf_headlevel.prefix_zero ww
    rcases Nat.eq_zero_or_pos i with i0 | ip
    · rw [i0, BottomTransport.cellR_zero] at e
      linarith
    · have h1 := Leaf_headparts.hp_cellR_ge_one β ip
      rw [Leaf_headparts.hp_cellR_one] at h1
      linarith
  · obtain ⟨d, hd⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
    rw [hd] at ww
    cases ww with
    | step a2 inside tail =>
      have h1 := Leaf_headparts.hp_prefix_le tail
      have h2 := (ReferenceBit.cell_bounds β i).1
      have lo : Theorem6.edge β 0 ≤ y := by
        rw [Theorem6.edge_zero]; linarith
      have hi : y < Theorem6.edge β (0 + 1) := by
        rw [Leaf_headparts.hp_edge_one]; linarith
      obtain ⟨hb, hi0⟩ := window_labels fa lo hi
      have TA : FusibleNumber.TheoremC.T y = 2 * y - 1 - β - gapOf β := by
        unfold FusibleNumber.TheoremC.T FusibleNumber.partner
        rw [hb, hi0]
        ring
      linarith

/-! ## Transport along the lag -/

/-- **Transport of the frame along `T^s`.** Under `IH P`, let N be the first stage-b point above
a fusible a of lag s, with (10)'s displacement `N − a = (b+1−T^s a)/2^s`; let `B > N` be of stage
b with `B − N < b_g` for a grid g of N (`s ≤ g`), and `4(B−N) ≤ N−a`. Then B runs s interior steps
of its strict chart to `T^s B = b+1+2^s(B−N)`, and `T^i a ≥ Sb+1` for every `i < s`. -/
theorem transport {P : ℚ} (ih : IH P) (b : OmegaBase) (s : ℕ) :
    ∀ {a N B : ℚ} {g : ℕ}, IsFusible a → Lag b a s → First b a N →
      N - a = (b.val + 1 - T^[s] a) / 2 ^ s → N < B → B ≤ P → OrderedOmegaDerivative b B →
      EnxLimit.Grid N g → B - N < bit g → s ≤ g → 4 * (B - N) ≤ N - a →
      InteriorPrefix B s (T^[s] B) ∧ T^[s] B = b.val + 1 + 2 ^ s * (B - N) ∧
        ∀ i < s, b.val + gapOf b.val + 1 ≤ T^[i] a := by
  induction s with
  | zero =>
    intro a N B g fa la fN eq NB BP wB gN BNg sg F1
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one, one_mul] at eq ⊢
    exact ⟨.nil B, by linarith, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ s ihs =>
    intro a N B g fa la fN eq NB BP wB gN BNg sg F1
    have b1 := b.2.2
    have ab : b.val + 1 ≤ a := by
      have := la.2 0 (Nat.succ_pos s)
      simpa using this
    have a1 : 1 ≤ a := by linarith
    have aN := fN.1
    have aP : a < P := by linarith
    have iv := strip_spec a1
    have fu : IsFusible (base a) := iv.1
    have lo : Theorem6.edge (base a) (idx a) ≤ a := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : a < Theorem6.edge (base a) (idx a + 1) := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
    have bu : b.val ≤ base a := (base_spec a1).2.2 _ b.2.1 (by linarith)
    have u1 : base a + 1 ≤ Theorem6.edge (base a) (idx a) := by
      rw [← Theorem6.edge_zero]; exact (Theorem6.edge_strict _).monotone (Nat.zero_le _)
    have iva := Theorem6.iv_of_edges fu lo hi
    have Ta : T a = ref a (base a) (idx a) := T_eq iva
    have good := ih a fa aP (base a) _ (idx a) iva
    have fTa : IsFusible (T a) := by rw [Ta]; exact good.1
    have Tlt : T a < base a + 1 := by rw [Ta]; exact ref_lt_top hi
    have hiW := orderedOmegaDerivative_bottom b (idx a + 1) fu bu
    have Nhi : N ≤ Theorem6.edge (base a) (idx a + 1) := fN.2.2 _ hi hiW
    have lag' : Lag b (T a) s := (Leaf_largerwitness.lag_succ ab).mp la
    have eq' : (b.val + 1 - T^[s] (T a)) / 2 ^ s = 2 * (N - a) := by
      rw [eq, Function.iterate_succ_apply, pow_succ]
      field_simp
    have topA : Theorem6.edge (base a) (idx a + 1) - a = (base a + 1 - T a) / 2 := by
      have := ref_affine (base a) a (Theorem6.edge (base a) (idx a + 1)) (idx a)
      rw [ref_top, ← Ta] at this
      linarith
    rcases Nhi.lt_or_eq with Nlt | Neq
    · -- N strictly inside a's window: B stays there too, and everything moves one lag down
      have Nlo : Theorem6.edge (base a) (idx a) < N := lo.trans_lt aN
      have N2 : 2 ≤ N := by linarith
      have NnB : ¬ Bottom N := not_bottom fu Nlo Nlt
      have gap := top_gap fu Nlo Nlt N2 NnB gN
      have Bhi : B < Theorem6.edge (base a) (idx a + 1) := by linarith
      have Blo : Theorem6.edge (base a) (idx a) < B := by linarith
      have B2 : 2 ≤ B := by linarith
      have BnB : ¬ Bottom B := not_bottom fu Blo Bhi
      have TN : T N = ref N (base a) (idx a) := T_eq (Theorem6.iv_of_edges fu Nlo.le Nlt)
      have TB : T B = ref B (base a) (idx a) := T_eq (Theorem6.iv_of_edges fu Blo.le Bhi)
      have affN : T N = T a + 2 * (N - a) := by rw [TN, Ta]; exact ref_affine _ _ _ _
      have affB : T B = T a + 2 * (B - a) := by rw [TB, Ta]; exact ref_affine _ _ _ _
      have NP : N ≤ P := by linarith
      have wTN : OrderedOmegaDerivative b (T N) := by
        rw [TN]; exact (orderedOmegaDerivative_window_iff b ih fu Nlo Nlt NP).mp fN.2.1
      have wTB : OrderedOmegaDerivative b (T B) := by
        rw [TB]; exact (orderedOmegaDerivative_window_iff b ih fu Blo Bhi BP).mp wB
      have fTN : First b (T a) (T N) := by
        refine ⟨by linarith, wTN, fun y ly wy => ?_⟩
        by_contra hy
        push Not at hy
        have az : a < a + (y - T a) / 2 := by linarith
        have zN : a + (y - T a) / 2 < N := by linarith
        have rz : ref (a + (y - T a) / 2) (base a) (idx a) = y := by
          rw [ref_affine (base a) a, ← Ta]; ring
        have wz := (orderedOmegaDerivative_window_iff b ih fu (lo.trans_lt az) (zN.trans Nlt)
          (by linarith)).mpr (by rw [rz]; exact wy)
        exact absurd (fN.2.2 _ az wz) (not_le.mpr zN)
      have gTN : EnxLimit.Grid (T N) (g - 1) := (StrictProof.stripTick N2 NnB gN).2.2.1
      have bg : bit (g - 1) = 2 * bit g := by
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        rw [Nat.add_sub_cancel, Theorem6.bit_succ]
        ring
      have TBP : T B ≤ P := (T_lt (by linarith : (1:ℚ) ≤ B)).le.trans BP
      obtain ⟨pre, val, hiS⟩ := ihs fTa lag' fTN (by rw [eq', affN]; ring) (by linarith) TBP
        wTB gTN (by rw [bg]; linarith) (by omega) (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        exact .step B2 BnB pre
      · rw [Function.iterate_succ_apply, val, pow_succ, affB, affN]
        ring
      · intro i hi'
        cases i with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          rcases Nat.eq_zero_or_pos s with s0 | sp
          · subst s0
            have e0 := eq'
            simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at e0
            have TNb : T N = b.val + 1 := by linarith
            have TNu : T N < base a + 1 := by rw [TN]; exact ref_lt_top Nlt
            have bu' : b.val < base a := by linarith
            have Sb : b.val + gapOf b.val ≤ base a := by
              by_contra h
              push Not at h
              exact (succ_eq b.2.1).2 _ fu ⟨bu', h⟩
            linarith
          · have h0 := hiS 0 sp
            simp only [Function.iterate_zero, id_eq] at h0
            have := T_lt a1
            linarith
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hiS j (by omega)
    · -- N at the upper edge of a's window: impossible
      exfalso
      rcases Nat.eq_zero_or_pos s with s0 | sp
      · -- lag one: the window has base b, and B lies strictly inside the next window
        subst s0
        simp only [zero_add, Function.iterate_one, pow_one] at eq
        have ub : base a = b.val := by rw [← Neq] at topA; linarith
        have W := edge_sub (base a) (idx a)
        have W₂ := edge_sub (base a) (idx a + 1)
        have Wpos : 0 < gapOf (base a) / 2 ^ (idx a + 1) := div_pos (gapOf_pos _) (by positivity)
        have half : gapOf (base a) / 2 ^ (idx a + 1 + 1) = gapOf (base a) / 2 ^ (idx a + 1) / 2 := by
          rw [pow_succ, div_div]
        have Blo : Theorem6.edge (base a) (idx a + 1) < B := by linarith
        have Bhi : B < Theorem6.edge (base a) (idx a + 1 + 1) := by linarith
        have w := (orderedOmegaDerivative_window_iff b ih fu Blo Bhi BP).mp wB
        have rlt : ref B (base a) (idx a + 1) < base a + 1 := ref_lt_top Bhi
        have first := orderedOmegaDerivative_first b
          (fun t ft ht => ih t ft (by linarith)) w
        linarith
      · -- lag at least two: the next window's upper edge is a stage-b point below u+1
        have Tab : b.val + 1 ≤ T a := by
          have := lag'.2 0 sp
          simpa using this
        have Ta1 : 1 ≤ T a := by linarith
        have iv' := strip_spec Ta1
        have fu' : IsFusible (base (T a)) := iv'.1
        have hi' : T a < Theorem6.edge (base (T a)) (idx (T a) + 1) := by
          simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv'.2.2.2.2.2
        have bu' : b.val ≤ base (T a) := (base_spec Ta1).2.2 _ b.2.1 (by linarith)
        have u1' : base (T a) ≤ T a - 1 := (base_spec Ta1).2.1
        have uu : base (T a) < base a := by linarith
        have Su : base (T a) + gapOf (base (T a)) ≤ base a := by
          by_contra h
          push Not at h
          exact (succ_eq fu').2 _ fu ⟨uu, h⟩
        have hiS' : Theorem6.edge (base (T a)) (idx (T a) + 1) < base a + 1 := by
          have e : Theorem6.edge (base (T a)) (idx (T a) + 1) = base (T a) + gapOf (base (T a)) +
              1 - gapOf (base (T a)) / 2 ^ (idx (T a) + 1) := rfl
          have := div_pos (gapOf_pos (base (T a))) (by positivity : (0:ℚ) < 2 ^ (idx (T a) + 1))
          linarith
        have w' := orderedOmegaDerivative_bottom b (idx (T a) + 1) fu' bu'
        have az : a < a + (Theorem6.edge (base (T a)) (idx (T a) + 1) - T a) / 2 := by linarith
        have zN : a + (Theorem6.edge (base (T a)) (idx (T a) + 1) - T a) / 2 < N := by
          rw [Neq]; linarith
        have rz : ref (a + (Theorem6.edge (base (T a)) (idx (T a) + 1) - T a) / 2) (base a) (idx a)
            = Theorem6.edge (base (T a)) (idx (T a) + 1) := by
          rw [ref_affine (base a) a, ← Ta]; ring
        have wz := (orderedOmegaDerivative_window_iff b ih fu (lo.trans_lt az)
          (zN.trans_le Nhi) (by linarith)).mpr (by rw [rz]; exact w')
        exact absurd (fN.2.2 _ az wz) (not_le.mpr zN)

/-! ## RhoSide at a positive lag -/

section Rho
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_headrow Leaf_headlevel
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- **The lag-coordinate facts** (at `Y = v`, `λ = 0`, `s ≥ 1`): B runs `s` interior
steps of its strict chart to `T^s B = b+1+2^s ρ` with `ρ = B − N = 2·gap v`, and `T^i a ≥ Sb+1`
for `i < s`. -/
theorem rho_transport (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) :
    fr.B - fr.N = 2 * gapOf v ∧ InteriorPrefix fr.B fr.s (T^[fr.s] fr.B) ∧
      T^[fr.s] fr.B = fr.cB.core + 1 + 2 ^ fr.s * (fr.B - fr.N) ∧
      ∀ i < fr.s, fr.cB.core + gapOf fr.cB.core + 1 ≤ T^[i] fr.cA.core := by
  have he : (((1 : ℤ)) : ℚ) = carry v X V r n H k := by rw [c1]; norm_num
  have nb : D + 2 ≠ M v n := by
    rcases column data hk he with ⟨k2, -, -⟩ | ⟨-, nb, -⟩
    · omega
    · exact nb
  have disp := head_disp data hk fr he rfl nb hY jA
  have ρ : fr.B - fr.N = 2 * gapOf v := by linarith
  refine ⟨ρ, ?_⟩
  have la := fr.cA.limit
  have lb := fr.cB.limit
  have gv := gapOf_pos v
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  have NB := N_le_B data hk fr
  obtain ⟨-, -, -, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have NP : fr.N ≤ P := NB.trans BP
  have pr := fr.proj
  -- v is a limit above a, so `v ≥ Z_run a`
  have r2 := S3Link.midpoint_rank_two data.ih la.1 pr NP (Or.inl ⟨la, lb⟩)
  rw [y] at r2
  have lv : Limit v := S3Core.limit_of_rank_one r2.pred
  have aN := pr.2.1.1
  have av : fr.cA.core < v := by linarith
  have Za : fr.cA.core + 2 * gapOf fr.cA.core ≤ v := MD.run_end_le la.1 lv av
  -- heights from (10)
  have hav : hmax fr.cA.core + 1 ≤ hmax v := by
    have := pr.2.2.2.2.2.2.1; rw [y] at this; exact this
  have hsv : fr.s + 1 + max (hmax (T^[fr.s] fr.cA.core)) (hmax fr.cB.core) ≤ hmax v := by
    have := pr.2.2.2.2.2.2.2; rw [y] at this; exact this
  have two : 2 * gapOf v = bit (hmax v) := Splits.two_gap v
  have gva : 2 * gapOf v ≤ gapOf fr.cA.core := by
    rw [two, Leaf_headparts.gap_bit]; exact Theorem6.bit_le hav
  have F1 : 4 * (fr.B - fr.N) ≤ fr.N - fr.cA.core := by linarith
  -- N lies on grid h(v) − 1
  obtain ⟨m, hm⟩ : ∃ m, hmax v = m + 1 := ⟨hmax v - 1, by omega⟩
  have gN : EnxLimit.Grid fr.N m := by
    have g2v : EnxLimit.Grid (2 * v) m := by
      obtain ⟨z, e⟩ := Splits.gridF data.fv (show hmax v ≤ m + 1 by omega)
      exact ⟨z, by rw [e, pow_succ]; field_simp⟩
    have ga : EnxLimit.Grid fr.cA.core m := Splits.gridF la.1 (by omega)
    have e : fr.N = 2 * v - fr.cA.core := by linarith
    rw [e]; exact gSub g2v ga
  have BNg : fr.B - fr.N < bit m := by
    rw [ρ, two, hm]; exact Theorem6.bit_lt (Nat.lt_succ_self m)
  have wB := witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB)
  exact transport data.ih (baseOf fr.cB) fr.s la.1 pr.1 pr.2.1 pr.2.2.2.2.1 (by linarith) BP wB
    gN BNg (by omega) F1

/-- **Funding at a positive lag** ("The image of B is not a translate, giving
`s + m_B < M`"): B's strict chart runs at least s steps, and ends at a positive index if exactly
s, so `s + m_B ≤ k`. Also the first positive edge of stage b: `gap(b)/2 ≤ 2^s ρ`. -/
theorem fund_pos (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k ∧
      gapOf fr.cB.core / 2 ≤ 2 ^ fr.s * (fr.B - fr.N) := by
  obtain ⟨ρ, pre, val, -⟩ := rho_transport data hk fr hY kM c1 jA jB lam0
  have βb : fr.cB.stage = fr.cB.core := by rw [← fr.cB.run, jB, RunWords.sj_zero]
  have gv := gapOf_pos v
  have ρpos : 0 < 2 ^ fr.s * (fr.B - fr.N) := by rw [ρ]; positivity
  have chart := fr.cB.lag.2.2
  have sp : fr.s ≤ fr.cB.p := by
    by_contra h
    push Not at h
    have f := (StrictCharts.first pre h).2
    rw [chart.to_trace.at_end] at f
    exact f (cell_bottom fr.cB.lag.1 _)
  obtain ⟨d, hd⟩ : ∃ d, fr.cB.p = fr.s + d := ⟨fr.cB.p - fr.s, by omega⟩
  rw [hd] at chart
  have tail := (StrictCharts.split chart).2
  have wS : StrictLag (T^[fr.s] fr.B) d fr.cB.stage fr.cB.i :=
    ⟨fr.cB.lag.1, fr.cB.lag.2.1, tail⟩
  rw [βb] at wS tail
  have edge := lam_edge_lag wS (by rw [val]; linarith) (by rw [val]; linarith)
  refine ⟨?_, by rw [val] at edge; linarith⟩
  have ipos : d = 0 → 0 < fr.cB.i := by
    intro d0
    rw [d0] at tail
    have e := prefix_zero tail
    by_contra hi
    have i0 : fr.cB.i = 0 := by omega
    rw [i0, BottomTransport.cellR_zero] at e
    linarith
  have pk := fr.cB.lag_le
  unfold S3Core.clock
  rcases Nat.eq_zero_or_pos d with d0 | dp
  · have := ipos d0
    split_ifs <;> omega
  · split_ifs <;> omega

/-- **a is eligible at a positive lag** ("a is eligible by the same rank test").
The lag of a at base Sb is s (`rho_transport`), so the projection of a at base Sb (witness
`A = a+1`) has first point `N + gap(b)/2^s` and lands at `v + gap(b)/2^{s+1} ≤ Z_run v` (first
positive edge, `fund_pos`). Rank two on a would make that landing a limit above v, hence
`Z_run v`, which has no left rank two. -/
theorem eligible_a_pos (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y = v) (kM : k + 1 = M v n)
    (c1 : carry v X V r n H k = 1) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (lam0 : fr.A - 1 - fr.cA.stage = 0) (s1 : 1 ≤ fr.s) : S3Core.Eligible fr.cA.core := by
  obtain ⟨ρ, -, -, hiS⟩ := rho_transport data hk fr hY kM c1 jA jB lam0
  obtain ⟨-, edge⟩ := fund_pos data hk fr hY kM c1 jA jB lam0
  have la := fr.cA.limit
  have lb := fr.cB.limit
  have fb := lb.1
  have gv := gapOf_pos v
  have gb := gapOf_pos fr.cB.core
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have Aeq : fr.A = fr.cA.core + 1 := by rw [αa] at lam0; linarith
  obtain ⟨-, -, Av, -⟩ := frame_le data hk fr
  have AP : fr.cA.core + 1 ≤ P := by rw [← Aeq]; exact Av.trans data.cut
  have h0 := hiS 0 s1
  simp only [Function.iterate_zero, id_eq] at h0
  have fSb : IsFusible (fr.cB.core + gapOf fr.cB.core) := (succ_eq fb).1
  have one : 1 ≤ fr.cB.core + gapOf fr.cB.core := by
    linarith [WalkAdapter.core_one fr.cB]
  let c : OmegaBase := ⟨fr.cB.core + gapOf fr.cB.core, fSb, one⟩
  have cv : c.val = fr.cB.core + gapOf fr.cB.core := rfl
  have pr := fr.proj
  have lagc : Lag c fr.cA.core fr.s := by
    refine ⟨?_, fun i hi => hiS i hi⟩
    have h1 : T^[fr.s] fr.cA.core < fr.cB.core + 1 := pr.1.1
    show _ < fr.cB.core + gapOf fr.cB.core + 1
    linarith
  have ca : c.val ≤ fr.cA.core := by rw [cv]; linarith
  have wit : OrderedOmegaDerivative c (fr.cA.core + 1) :=
    orderedOmegaDerivative_translate c la.1 ca
  obtain ⟨s', N', pr', N'W⟩ :=
    S3Project.projection data.ih c la.1 ca (by linarith) AP wit
  have ss : s' = fr.s := S3Project.Lag.unique pr'.1 lagc
  have N'P : N' ≤ P := N'W.trans AP
  have d1 : N' - fr.cA.core = (c.val + 1 - T^[s'] fr.cA.core) / 2 ^ s' := pr'.2.2.2.2.1
  have d2 : fr.N - fr.cA.core = (fr.cB.core + 1 - T^[fr.s] fr.cA.core) / 2 ^ fr.s :=
    pr.2.2.2.2.1
  rw [ss] at d1
  have dN : N' - fr.N = gapOf fr.cB.core / 2 ^ fr.s := by
    have e : N' - fr.N = (N' - fr.cA.core) - (fr.N - fr.cA.core) := by ring
    rw [e, d1, d2, cv]
    ring
  have land : (fr.cA.core + N') / 2 = v + gapOf fr.cB.core / 2 ^ fr.s / 2 := by
    linarith
  have up : gapOf fr.cB.core / 2 ^ fr.s / 2 ≤ 2 * gapOf v := by
    rw [ρ] at edge
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have lo : 0 < gapOf fr.cB.core / 2 ^ fr.s / 2 := by positivity
  rw [S3Core.eligible_iff la]
  intro r2
  have rv := S3Link.midpoint_rank_two data.ih la.1 pr' N'P (Or.inr (Or.inl r2))
  have lim := S3Core.limit_of_rank_one rv.pred
  have vL : v < (fr.cA.core + N') / 2 := by rw [land]; linarith
  have hiZ : v + 2 * gapOf v ≤ (fr.cA.core + N') / 2 := MD.run_end_le data.fv lim vL
  have eq : (fr.cA.core + N') / 2 = v + 2 * gapOf v := by rw [land] at hiZ ⊢; linarith
  rw [eq] at rv
  exact run_top_not_left_rank_two data.fv rv

/-- **`RhoSidePos` is proved**: `LeafHeadParts`'s open input, with no hypothesis. -/
theorem rhoSidePos : Leaf_headparts.RhoSidePos := by
  intro P v X V r n D l H data k hk fr hY kM c1 jA jB lam0 s1
  exact ⟨eligible_a_pos data hk fr hY kM c1 jA jB lam0 s1,
    (fund_pos data hk fr hY kM c1 jA jB lam0).1⟩

/-- **`RhoSide` in full** (every lag). -/
theorem rhoSide : Leaf_headlevel.RhoSide := Leaf_headparts.rhoSide_of_pos rhoSidePos

/-- **HeadLevel from the lag bound alone** (at Y = v). -/
theorem headLevel_of_lag (hlag : Leaf_headparts.HeadLagPos) : Leaf_headrow.HeadLevel :=
  Leaf_headparts.headLevel_of_pos hlag rhoSidePos

/-- **Plug-in:** the leaf `HeadRow` from the lag bound alone. -/
theorem headRow_of_lag (hlag : Leaf_headparts.HeadLagPos) : Leaf_headwalk.HeadRow :=
  Leaf_headparts.headRow_of_pos hlag rhoSidePos

end Rho

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.ref_lt_top
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.not_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.top_gap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.lam_edge_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.transport
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.rho_transport
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.fund_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.eligible_a_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.rhoSidePos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.rhoSide
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.headLevel_of_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos.headRow_of_lag

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rhopos
