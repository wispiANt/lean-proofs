-- `LeafRemovalCount`: the run removal of case 3 of the joint trace, with its step count
module

public import Fusible.LeafRungHeight

@[expose] public section

/-! **Removing both runs, counted at the run limit.**

From the landing `L = Y − b_K` the walk must reach the new projection `Y' = fr.Y` with precision
at least `K+2+max(I,J)` in at least `I+J` steps (`Leaf_jointthreeshifts.RunRemoval`). With the
rectangle displacement, `L − Y'` is two runs of bits ending at `b_{K+1}`:
`L − Y' = (b_{K+1−I'} − b_{K+1}) + (b_{K+1−J'} − b_{K+1})`, where `(I',J')` is `(I,J)` in double
equality and the short side's run is one shorter otherwise.

The count comes from the "fixed limit on the second run": the run limit
`Z(Y') = Y' + b_{h(Y')}` over the new projection.
* `to_limit`: from any limit L at precision `P = h(L)+1` the walk reaches any limit y ≥ 1 on grid P
  below it with precision `q`, `q + c + 1 ≥ 2P` whenever `b_c ≤ L − y` (the compiled `descent`,
  after `run_down` when L is itself a run limit).
* `run_limit_finish`: at `Z(Y')` the last erasure `b_{h(Y')}` lands on Y' exactly; at a limit,
  erasing a coarse place takes at least `q − h(Y') + 1` actual steps (`counted_cell_erasure`).
  `Leaf_twoarmwalk.Chain` counts such an erasure as one step, so this count is invisible to
  `RemovalChain`; the trace is built directly and gives `RunRemoval`.
* `count`: with the height window `K+1 ≤ h(Y') + min(I',J')`, `h(Y') + min(I',J') + K + 2 ≤ 2P`,
  `h(Y') ≤ P` (`P = h(L)+1`), the three cases
  `max = 0` (Y' = L), `max = 1` (one bit, `one_bit_finish`) and `max ≥ 2` (`run_limit_finish` with
  `c = K+2−max`) give both bounds.

Where the new projection is deep (just below 2, height far above K), Z(Y') is too fine; a coarser
parent limit W with `W − b_k = Y'` does the same job (`parent_finish`, `Parent`).
Named input: `RemovalShape` (per case, `Window` or `Parent`). Nothing is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_removalcount
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open ColumnWalkCore (State)
open Leaf_twoarmwalk (Chain chain_walk)
open Leaf_chains (chain_trans)
open Leaf_descent (two_bit_succ two_gap_bit)
open Leaf_rungheight (NonRun RunDownAt DescentAt off_grid lim_grid fus_grid)
open Leaf_jointtrace (Runs Setup Smaller Larger)
noncomputable section

/-! ## The walk to a limit, from any limit -/

/-- **To a limit.** From a limit z > 1 at precision `P = h(z)+1` to a limit y ≥ 1 on
grid P below it with `z − y ≥ b_c`, a chain arrives with `2P ≤ q + c + 1`. A non-run z is the
compiled `descent`; a run limit first runs down its ladder (`run_down`). -/
theorem to_limit {z y : ℚ} {c : ℕ} (fz : IsFusible z) (z1 : 1 < z) (ns : ¬ IsSucc z)
    (fy : IsFusible y) (ny : ¬ IsSucc y) (y1 : 1 ≤ y) (yz : y < z)
    (gy : EnxLimit.Grid y (hmax z + 1)) (hc : bit c ≤ z - y) :
    ∃ q d : ℕ, Chain z (hmax z + 1) y q d ∧ 2 * (hmax z + 1) ≤ q + c + 1 := by
  obtain ⟨u, t, d1, ch1, fu, nu, yu, uz, alt, hzu, e⟩ :=
    (Leaf_rungheight.run_down fz : RunDownAt z) z1 ns (hmax z + 1) le_rfl y fy ny y1 yz gy
  have bz := bit_pos (hmax z)
  rcases yu.lt_or_eq with yu' | uy
  · have nru : NonRun u := by
      rcases alt with h | h
      · exact absurd h (ne_of_gt yu')
      · exact h
    have u1 : 1 < u := by linarith
    have gyu : EnxLimit.Grid y (hmax z + 1 + t) := gUp gy (by omega)
    by_cases h3 : c + 2 ≤ hmax u
    · have b1 : bit (hmax u) ≤ bit (c + 2) := bit_le h3
      have b2 : 2 * bit (c + 2) = bit (c + 1) := two_bit_succ (c + 1)
      have b3 : 2 * bit (c + 1) = bit c := two_bit_succ c
      have far : bit (c + 1) ≤ u - y := by linarith
      obtain ⟨q, d2, ch2, hq, -⟩ := (Leaf_rungheight.descent fu : DescentAt u) u1 nu nru (hmax z + 1 + t)
        (by omega) y fy ny y1 yu' gyu (c + 1) far
      exact ⟨q, d1 + d2, chain_trans ch1 ch2, by omega⟩
    · have gu : EnxLimit.Grid u (hmax z + 1 + t) := Splits.gridF fu (by omega)
      have st : y + 1 / 2 ^ (hmax z + 1 + t) ≤ u := gStep gyu gu yu'
      change y + bit (hmax z + 1 + t) ≤ u at st
      obtain ⟨q, d2, ch2, hq, -⟩ := (Leaf_rungheight.descent fu : DescentAt u) u1 nu nru (hmax z + 1 + t)
        (by omega) y fy ny y1 yu' gyu (hmax z + 1 + t) (by linarith)
      exact ⟨q, d1 + d2, chain_trans ch1 ch2, by omega⟩
  · rw [← uy] at ch1 e hzu
    refine ⟨hmax z + 1 + t, d1, ch1, ?_⟩
    by_contra hcon
    have cu : c + 1 ≤ hmax y := by omega
    have b1 : bit (hmax y) ≤ bit (c + 1) := bit_le cu
    have b2 : 2 * bit (c + 1) = bit c := two_bit_succ c
    linarith

/-! ## The counted last erasure at the run limit -/

/-- **The fixed limit on the second run.** If the run limit
`Z(Y) = Y + b_{h(Y)}` lies below L with `L − Z(Y) ≥ b_c`, the walk from the landing cell
`cellR L 0` reaches the cell over Y with precision `≥ 2P − c` and at least `2P − c − h(Y)` steps,
`P = h(L)+1`: `to_limit` to Z(Y), then the erasure of `b_{h(Y)}` at the limit Z(Y), which takes at
least `q − h(Y) + 1` steps (`counted_cell_erasure`). -/
theorem run_limit_finish {L Y : ℚ} {c : ℕ} (fL : IsFusible L) (L1 : 1 < L) (nL : ¬ IsSucc L)
    (fY : IsFusible Y) (nY : ¬ IsSucc Y) (Y1 : 1 ≤ Y) (hZL : Theorem6.Z Y < L)
    (hP : hmax Y ≤ hmax L + 1) (hc : bit c ≤ L - Theorem6.Z Y) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      2 * (hmax L + 1) ≤ hmax Y + 1 + n' + c ∧ 2 * (hmax L + 1) ≤ d + hmax Y + c := by
  have Y0 : 0 < Y := by linarith
  obtain ⟨fZ, Z0, nZ⟩ := SE1.runlim_ns fY
  have hZh : hmax (Y + 2 * gapOf Y) = hmax Y + 1 := SE1.lim_full fY Y0 nY
  change Y + 2 * gapOf Y < L at hZL
  change bit c ≤ L - (Y + 2 * gapOf Y) at hc
  have eZ : Y + 2 * gapOf Y - bit (hmax Y) = Y := by rw [two_gap_bit]; ring
  have gZ : EnxLimit.Grid (Y + 2 * gapOf Y) (hmax Y) := by
    have h := lim_grid fZ Z0 nZ
    rwa [hZh, Nat.add_sub_cancel] at h
  have Z1 : 1 ≤ Y + 2 * gapOf Y := by linarith [gapOf_pos Y]
  obtain ⟨q, d, ch, hq⟩ := to_limit fL L1 nL fZ nZ Z1 hZL (gUp gZ hP) hc
  obtain ⟨d1, n1, t1, -, qq⟩ := chain_walk ch 0 (by omega)
  obtain ⟨d2, m, -, t2, -, hm, hd⟩ :=
    counted_cell_erasure fZ Z0 n1 (hmax Y) gZ (by omega) (fun s => absurd s nZ)
  rw [eZ] at t2
  have t2' : CellTrace 2 (cellR (Y + 2 * gapOf Y) n1) d2 (cellR Y m) := t2.lower (by linarith)
  have hd' := hd nZ
  rw [hZh] at qq hm hd'
  exact ⟨d1 + d2, m, t1.append t2', by omega, by omega⟩

/-- **One bit (runs of length at most one).** If `L − b_k = Y` with L a limit on
grid `k ≤ h(L)+1`, the erasure at L reaches the cell over Y at precision `≥ h(L)+1 + h(Y)+1 − k`
in at least `h(L) + 2 − k` steps (`counted_cell_erasure`). -/
theorem one_bit_finish {L Y : ℚ} {k : ℕ} (fL : IsFusible L) (L0 : 0 < L) (nL : ¬ IsSucc L)
    (gL : EnxLimit.Grid L k) (kP : k ≤ hmax L + 1) (hY : L - bit k = Y) (Y1 : 1 ≤ Y) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      hmax L + 1 + (hmax Y + 1) ≤ hmax Y + 1 + n' + k ∧ hmax L + 2 ≤ d + k := by
  obtain ⟨d, m, -, t, -, hm, hd⟩ :=
    counted_cell_erasure fL L0 0 k gL (by omega) (fun s => absurd s nL)
  rw [hY] at t
  have hd' := hd nL
  exact ⟨d, m, t.lower (by linarith), by omega, by omega⟩

/-! ## The count -/

/-- **The height window and the displacement.** For the
landing L and the new projection Y at precision K with effective run lengths a, b:
`L − Y = (b_{K+1−a} − b_{K+1}) + (b_{K+1−b} − b_{K+1})`, `a, b ≤ K`,
`K + 1 ≤ h(Y) + min(a,b)`, and the upper end `h(Y) + min(a,b) + K + 2 ≤ 2 (h(L)+1)` with
`h(Y) ≤ h(L)+1` (Z(Y) on the landing's grid). With `h(L)+1 ≥ K+2` the upper end follows from
`h(Y) + min(a,b) ≤ K + 2`. -/
structure Window (L Y : ℚ) (K a b : ℕ) : Prop where
  disp : L - Y = (bit (K + 1 - a) - bit (K + 1)) + (bit (K + 1 - b) - bit (K + 1))
  aK : a ≤ K
  bK : b ≤ K
  low : K + 1 ≤ hmax Y + min a b
  high : hmax Y + min a b + K + 2 ≤ 2 * (hmax L + 1)
  grid : hmax Y ≤ hmax L + 1

/-- The count with the longer run named first (`b ≤ a`). -/
theorem count_le {L Y : ℚ} {K a b : ℕ} (fL : IsFusible L) (nL : ¬ IsSucc L)
    (gL : EnxLimit.Grid L K) (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y)
    (Y1 : 1 ≤ Y) (ba : b ≤ a) (aK : a ≤ K)
    (disp : L - Y = (bit (K + 1 - a) - bit (K + 1)) + (bit (K + 1 - b) - bit (K + 1)))
    (low : K + 1 ≤ hmax Y + b) (high : hmax Y + b + K + 2 ≤ 2 * (hmax L + 1))
    (hgrid : hmax Y ≤ hmax L + 1) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧ K + 2 + a ≤ hmax Y + 1 + n' ∧ a + b ≤ d := by
  have bK1 := two_bit_succ K
  rcases Nat.lt_or_ge a 2 with a2 | a2
  · interval_cases a <;> interval_cases b
    · simp only [Nat.sub_zero, sub_self, add_zero] at disp
      have e : Y = L := by linarith
      subst e
      exact ⟨0, 0, .nil _, by omega, le_rfl⟩
    · simp only [Nat.sub_zero, Nat.add_sub_cancel, sub_self, add_zero] at disp
      have hY : L - bit (K + 1) = Y := by linarith
      have L0 : 0 < L := by linarith [bit_pos (K + 1)]
      obtain ⟨d, n', t, hp, hs⟩ := one_bit_finish fL L0 nL (gUp gL (by omega)) (by omega) hY Y1
      exact ⟨d, n', t, by omega, by omega⟩
    · simp only [Nat.add_sub_cancel] at disp
      have hY : L - bit K = Y := by linarith
      have L0 : 0 < L := by linarith [bit_pos K]
      obtain ⟨d, n', t, hp, hs⟩ := one_bit_finish fL L0 nL gL (by omega) hY Y1
      exact ⟨d, n', t, by omega, by omega⟩
  · have e1 := two_bit_succ (K + 1 - a)
    rw [show K + 1 - a + 1 = K + 2 - a by omega] at e1
    have b1 : bit (hmax Y) ≤ bit (K + 1 - b) := bit_le (by omega)
    have b2 : bit K ≤ bit (K + 2 - a) := bit_le (by omega)
    have b3 : bit (K + 1) ≤ bit (K + 1 - b) := bit_le (by omega)
    have bp := bit_pos (K + 2 - a)
    have farU : bit (K + 2 - a) ≤ L - (Y + bit (hmax Y)) := by linarith
    have hZ : Theorem6.Z Y = Y + bit (hmax Y) := by
      show Y + 2 * gapOf Y = Y + bit (hmax Y); rw [two_gap_bit]
    have L1 : 1 < L := by linarith [bit_pos (hmax Y)]
    obtain ⟨d, n', t, hp, hs⟩ := run_limit_finish fL L1 nL fY nY Y1
      (by rw [hZ]; linarith) hgrid (by rw [hZ]; exact farU)
    exact ⟨d, n', t, by omega, by omega⟩

/-- **The count, no hypothesis beyond the window.** From the landing
cell `cellR L 0` (L a limit on grid K with `h(L)+1 ≥ K+2`) to the cell over the new projection Y:
precision at least `K+2+max(a,b)` and at least `a+b` steps. -/
theorem count {L Y : ℚ} {K a b : ℕ} (fL : IsFusible L) (nL : ¬ IsSucc L)
    (gL : EnxLimit.Grid L K) (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y)
    (Y1 : 1 ≤ Y) (w : Window L Y K a b) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      K + 2 + max a b ≤ hmax Y + 1 + n' ∧ a + b ≤ d := by
  rcases le_total b a with ba | ab
  · obtain ⟨d, n', t, hp, hs⟩ := count_le fL nL gL hL fY nY Y1 ba w.aK w.disp
      (by have := w.low; rw [min_eq_right ba] at this; exact this)
      (by have := w.high; rw [min_eq_right ba] at this; exact this) w.grid
    exact ⟨d, n', t, by rw [max_eq_left ba]; exact hp, hs⟩
  · obtain ⟨d, n', t, hp, hs⟩ := count_le fL nL gL hL fY nY Y1 ab w.bK
      (by rw [w.disp]; ring)
      (by have := w.low; rw [min_eq_left ab] at this; exact this)
      (by have := w.high; rw [min_eq_left ab] at this; exact this) w.grid
    exact ⟨d, n', t, by rw [max_eq_right ab]; exact hp, by omega⟩

/-! ## A coarser fixed limit -/

/-- **Any parent limit.** If a limit W with `W − b_k = Y` (W on grid k, `k ≤ h(W)+1`,
`k ≤ h(L)+1`) lies below L with `L − W ≥ b_c`, the walk from `cellR L 0` reaches the cell over Y
with precision `≥ h(Y) + 2P − c − k` in at least `2P − c − k` steps (`P = h(L)+1`). `Z(Y)` is the
case `k = h(Y)`; a coarser parent (e.g. W = 2 above a deep Y = 2 − b_k) counts more steps. -/
theorem parent_finish {L W Y : ℚ} {k c : ℕ} (fL : IsFusible L) (L1 : 1 < L) (nL : ¬ IsSucc L)
    (fW : IsFusible W) (nW : ¬ IsSucc W) (gW : EnxLimit.Grid W k) (kW : k ≤ hmax W + 1)
    (kL : k ≤ hmax L + 1) (hY : W - bit k = Y) (Y1 : 1 ≤ Y) (fY : IsFusible Y) (nY : ¬ IsSucc Y)
    (WL : W < L) (hc : bit c ≤ L - W) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      2 * (hmax L + 1) + hmax Y ≤ hmax Y + 1 + n' + c + k ∧ 2 * (hmax L + 1) ≤ d + c + k := by
  have W₁ : 1 ≤ W := by linarith [bit_pos k]
  have W₀ : 0 < W := by linarith
  obtain ⟨q, d, ch, hq⟩ := to_limit fL L1 nL fW nW W₁ WL (gUp gW kL) hc
  obtain ⟨d1, n1, t1, -, qq⟩ := chain_walk ch 0 (by omega)
  obtain ⟨d2, m, -, t2, -, hm, hd⟩ :=
    counted_cell_erasure fW W₀ n1 k gW (by omega) (fun s => absurd s nW)
  rw [hY] at t2
  have t2' : CellTrace 2 (cellR W n1) d2 (cellR Y m) := t2.lower (by linarith)
  have hd' := hd nW
  exact ⟨d1 + d2, m, t1.append t2', by omega, by omega⟩

/-- **The parent route.** The run removal's counts from a parent limit
of the new projection: either Y is L (no runs), or W = L is itself a parent (`L − b_k = Y`), or a
parent W below L with `L − W ≥ b_c`, with the precision and step inequalities of `one_bit_finish`
and `parent_finish`. -/
def Parent (L Y : ℚ) (K a b : ℕ) : Prop :=
  (Y = L ∧ a + b = 0) ∨
  (∃ k : ℕ, EnxLimit.Grid L k ∧ k ≤ hmax L + 1 ∧ L - bit k = Y ∧
    K + 2 + max a b + k ≤ hmax L + 1 + (hmax Y + 1) ∧ a + b + k ≤ hmax L + 2) ∨
  (∃ (W : ℚ) (k c : ℕ), IsFusible W ∧ ¬ IsSucc W ∧ EnxLimit.Grid W k ∧ k ≤ hmax W + 1 ∧
    k ≤ hmax L + 1 ∧ W - bit k = Y ∧ W < L ∧ bit c ≤ L - W ∧
    K + 2 + max a b + c + k ≤ 2 * (hmax L + 1) + hmax Y ∧ a + b + c + k ≤ 2 * (hmax L + 1))

/-- The count from a parent limit. -/
theorem parent_count {L Y : ℚ} {K a b : ℕ} (fL : IsFusible L) (nL : ¬ IsSucc L)
    (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y) (Y1 : 1 ≤ Y)
    (pa : Parent L Y K a b) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      K + 2 + max a b ≤ hmax Y + 1 + n' ∧ a + b ≤ d := by
  rcases pa with ⟨e, ab⟩ | ⟨k, gL, kL, hY, i1, i2⟩ | ⟨W, k, c, fW, nW, gW, kW, kL, hY, WL, hc, i1, i2⟩
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    subst e
    exact ⟨0, 0, .nil _, by rw [max_self]; omega, le_rfl⟩
  · have L0 : 0 < L := by linarith [bit_pos k]
    obtain ⟨d, n', t, hp, hs⟩ := one_bit_finish fL L0 nL gL kL hY Y1
    exact ⟨d, n', t, by omega, by omega⟩
  · have L1 : 1 < L := by linarith [bit_pos k]
    obtain ⟨d, n', t, hp, hs⟩ := parent_finish fL L1 nL fW nW gW kW kL hY Y1 fY nY WL hc
    exact ⟨d, n', t, by omega, by omega⟩

/-- Either route: the height window (run limit `Z(Y)`) or a parent limit. -/
def Route (L Y : ℚ) (K a b : ℕ) : Prop := Window L Y K a b ∨ Parent L Y K a b

theorem route_count {L Y : ℚ} {K a b : ℕ} (fL : IsFusible L) (nL : ¬ IsSucc L)
    (gL : EnxLimit.Grid L K) (hL : K + 2 ≤ hmax L + 1) (fY : IsFusible Y) (nY : ¬ IsSucc Y)
    (Y1 : 1 ≤ Y) (r : Route L Y K a b) :
    ∃ d n', CellTrace 2 (cellR L 0) d (cellR Y n') ∧
      K + 2 + max a b ≤ hmax Y + 1 + n' ∧ a + b ≤ d := by
  rcases r with w | pa
  · exact count fL nL gL hL fY nY Y1 w
  · exact parent_count fL nL hL fY nY Y1 pa

/-! ## The landing and the new projection -/

/-- The landing `L = Y − b_K` of case 3 is a fusible limit on grid K of height at least K+1
(`Leaf_jointthreeshifts.landing` and `S3Link.two_mates_gain`). It is not a successor:
a successor of height `h ≥ K+1` lies off grid `h − 1 ≥ K`. -/
theorem landing_facts {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (hY : st.Y = Y)
    (hK : st.K = hmax Y + 1 + kk) :
    IsFusible (Y - bit st.K) ∧ ¬ IsSucc (Y - bit st.K) ∧ EnxLimit.Grid (Y - bit st.K) st.K ∧
      st.K + 2 ≤ hmax (Y - bit st.K) + 1 := by
  have hY' : (st.cA.core + st.N) / 2 = Y := hY
  have fY : IsFusible Y := by rw [← hY']; exact st.proj.2.2.2.2.2.1
  have gY : EnxLimit.Grid ((st.cA.core + st.N) / 2) (hmax Y + kk) := by
    rw [hY']; exact Splits.gridF fY (by omega)
  obtain ⟨fL, -⟩ := S3Link.two_mates_gain data.ih st.cA.limit.1 st.proj
    (Leaf_jointthreeshifts.N_le data st) (Or.inl ⟨st.cA.limit, st.cB.limit⟩) gY
  rw [hY'] at fL
  have eK : bit st.K = bit (hmax Y + kk + 1) := by
    rw [hK, show hmax Y + 1 + kk = hmax Y + kk + 1 by omega]
  rw [← eK] at fL
  have hL := (Leaf_jointthreeshifts.landing data st hY hK).2
  have gL : EnxLimit.Grid (Y - bit st.K) st.K :=
    gSub (Splits.gridF fY (by omega)) (gPow _ _ le_rfl)
  refine ⟨fL, ?_, gL, by omega⟩
  intro sL
  obtain ⟨p, fp, e, -, hh⟩ := MonP.succ_facts sL
  have ep : Y - bit st.K = p + bit (hmax (Y - bit st.K)) := by rw [hh]; exact e
  have gp : EnxLimit.Grid p (hmax (Y - bit st.K) - 1) := by
    have := fus_grid fp
    rwa [show hmax (Y - bit st.K) - 1 = hmax p by omega]
  exact off_grid (show hmax (Y - bit st.K) - 1 < hmax (Y - bit st.K) by omega) gp
    (by rw [← ep]; exact gUp gL (by omega))

/-- `N ≤ P` for a frame (as `Leaf_jointthreeshifts.N_le` for a walk state). -/
theorem frame_N_le {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : CWStart.Frame P v X V H k) : fr.N ≤ P := by
  obtain ⟨⟨lt, -⟩, -, -, bx, hN, -⟩ := fr.proj
  have p1 : (1:ℚ) ≤ 2 ^ fr.s := one_le_pow₀ (by norm_num)
  have nn : (0:ℚ) ≤ (ColumnWalkCore.baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core := by linarith
  have q : ((ColumnWalkCore.baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core) / 2 ^ fr.s ≤
      (ColumnWalkCore.baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core := div_le_self nn p1
  have := Leaf_jointthreeshifts.core_le_stage fr.cA
  have := fr.cA.stage_le
  have := data.cut
  linarith

/-- The new projection `Y' = (a'+N')/2` of a frame is a limit ≥ 1 (`S3Link.limit_midpoint`: the
smaller core is a limit; `a' ≥ 1`, `N' ≥ a'`). -/
theorem frame_limit {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : CWStart.Frame P v X V H k) : IsFusible fr.Y ∧ ¬ IsSucc fr.Y ∧ 1 ≤ fr.Y := by
  have lim := S3Link.limit_midpoint data.ih fr.cA.limit.1 fr.proj (frame_N_le data fr)
    fr.cB.limit
  have a1 := WalkAdapter.core_one fr.cA
  have aN := fr.proj.2.1.1
  exact ⟨lim.1, lim.2.2, by unfold CWStart.Frame.Y; linarith⟩

/-! ## RunRemoval -/

/-- **Named input `RemovalShape`.** In case 3 of the joint
trace (binders of `Leaf_jointthreeshifts.RunRemoval`), with the new run lengths I, J read by arm:
the landing `L = Y − b_K` and the new projection `fr.Y` stand in `Window` with effective run
lengths `(I, J)` in double equality, `(I−1, J)` if A is short, `(I, J−1)` if B is short. The
displacement is the rectangle's two displacement formulas (`Leaf_jointthreeshifts.displaced`,
`three_shifts`) with `a − a' = b_{m_A−I}`, `b − b' = b_{m_B−J}`; the lower end of the height window
is `Projection`'s `h(a')+1 ≤ h(Y')`, `s+1+h(b') ≤ h(Y')` with `h(a')+I = m_A`, `h(b')+J = m_B`; the
upper end `h(Y') + min + K + 2 ≤ 2(h(L)+1)`, `h(Y') ≤ h(L)+1` is the new projection's height law
against the landing's. -/
def RemovalShape : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ I J : ℕ, Runs st fr I J ∧
      (st.mA = st.K → st.s + st.mB = st.K → Route (Y - bit st.K) fr.Y st.K I J) ∧
      (st.mA = st.K + 1 → Route (Y - bit st.K) fr.Y st.K (I - 1) J) ∧
      (st.s + st.mB = st.K + 1 → Route (Y - bit st.K) fr.Y st.K I (J - 1))

/-- At a joint visit (`Setup`: level 0, both margins ≤ 0, `j_A = j_B = 0`) exactly one of the
three cases holds: double equality, A short (`m_A = K+1`), B short (`s+m_B = K+1`). -/
theorem cases3 {P v X V r : ℚ} {n D l H k : ℕ} {data : Integration.Local P v X V r n D l H}
    {Y : ℚ} {kk : ℕ} {st : State P v X V H k (cellR Y kk)} {fr : CWStart.Frame P v X V H (k+1)}
    (S : Setup data st fr) :
    (st.mA = st.K ∧ st.s + st.mB = st.K) ∨ (st.mA = st.K + 1 ∧ st.s + st.mB = st.K) ∨
      (st.mA = st.K ∧ st.s + st.mB = st.K + 1) := by
  have ja := S.ja
  have jb := S.jb
  have a0 : (st.K : ℤ) - st.mA - st.cB.j ≤ 0 := S.a0
  have b0 : (st.K : ℤ) - st.s - st.mB - st.cA.j ≤ 0 := S.b0
  rw [jb] at a0
  rw [ja] at b0
  have lv := S.lv
  unfold ColumnWalkCore.State.Level at lv
  rcases lv with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    simp only [ColumnWalkCore.State.A0, ColumnWalkCore.State.B0, ja, jb] at h1 h2 <;>
    push_cast at a0 b0 h1 h2 <;> omega

/-- **`Leaf_jointthreeshifts.RunRemoval`, PROVED UNDER `RemovalShape`.** The landing is a limit on grid K with precision ≥ K+2 (`landing_facts`), the new
projection a limit ≥ 1 (`frame_limit`); `count` in the one case that holds (`cases3`). -/
theorem runRemoval (rs : RemovalShape) : Leaf_jointthreeshifts.RunRemoval := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, runs, w₁, w₂, w₃⟩ := rs data st fr S n1 n2
  obtain ⟨fL, nL, gL, hL⟩ := landing_facts data st S.hY S.hK
  obtain ⟨fY', nY', Y'1⟩ := frame_limit data fr
  rcases cases3 S with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := route_count fL nL gL hL fY' nY' Y'1 (w₁ h1 h2)
    exact ⟨I, J, d, kk', runs, t, fun _ _ => ⟨hp, hs⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := route_count fL nL gL hL fY' nY' Y'1 (w₂ h1)
    exact ⟨I, J, d, kk', runs, t, fun h => absurd h (by omega), fun _ => ⟨hp, hs⟩,
      fun h => absurd h (by omega)⟩
  · obtain ⟨d, kk', t, hp, hs⟩ := route_count fL nL gL hL fY' nY' Y'1 (w₃ h2)
    rw [max_comm] at hp
    exact ⟨I, J, d, kk', runs, t, fun _ h => absurd h (by omega), fun h => absurd h (by omega),
      fun _ => ⟨hp, hs⟩⟩

/-- `Leaf_jointtrace.ThreeShifts` under `RectLag` and `RemovalShape`. -/
theorem threeShifts (rl : Leaf_jointthreeshifts.RectLag) (rs : RemovalShape) :
    Leaf_jointtrace.ThreeShifts :=
  Leaf_jointthreeshifts.threeShifts rl (runRemoval rs)

#print axioms to_limit
#print axioms run_limit_finish
#print axioms one_bit_finish
#print axioms count_le
#print axioms count
#print axioms parent_finish
#print axioms parent_count
#print axioms route_count
#print axioms landing_facts
#print axioms frame_N_le
#print axioms frame_limit
#print axioms cases3
#print axioms runRemoval
#print axioms threeShifts

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_removalcount
