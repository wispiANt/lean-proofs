module

public import Fusible.S3Transport
public import Fusible.StrictChartGeometry

@[expose] public section

/-! Transport through a bottom on the lag orbit.

`transport` is the unrestricted statement planned for the transport step: no
alignment hypothesis on the lag orbit. The proof is the induction in image
coordinates over the chart of a (base v, index i, shell exponent J = h(v)+1+i, cap
E = edge v (i+1)):

* (i) `T_conj`, `lift_trace`, `cellR_ref`, `lift_visit`: t ↦ ref(t−1)+1 conjugates T on the
  chart; an image visit lifts with the same length and one more precision.
* (ii) the cap walk: a visit at B ≥ E reaches E without losing precision (grid visit), and one
  precision is subtracted at the cap, valid since h(E) > h(v+1) by fusion.
* (iii) `translate_chain`, `cap_walk`: at a bottom (J ≥ m′) the walk departs once at each limit
  translate v+1+b_j, j0 ≤ j ≤ h(v)+1, before the cap: the J−m′+1 gains.

Lag zero is `S3Transport`'s `transport_aligned` (not reproved). Only `IH P` and the
caller data enter; no named hypothesis structure is needed. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.BottomTransport
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
open S3Project (Projection Lag First)
noncomputable section

/-! ### Chart arithmetic -/

theorem aff (v x y : ℚ) (i : ℕ) : ref y v i = ref x v i + 2 * (y - x) := by
  unfold ref partner; ring

theorem gap_div (y : ℚ) (n : ℕ) : gapOf y / 2 ^ n = bit (hmax y + 1 + n) := by
  unfold gapOf bit; rw [pow_add]; ring

theorem edge_bit (v : ℚ) (n : ℕ) :
    Theorem6.edge v n = v + bit (hmax v + 1) + 1 - bit (hmax v + 1 + n) := by
  rw [Theorem6.edge, gap_div]; rfl

theorem edge_diff (v : ℚ) (i : ℕ) :
    Theorem6.edge v (i + 1) = Theorem6.edge v i + bit (hmax v + 1 + i + 1) := by
  rw [edge_bit, edge_bit, show hmax v + 1 + (i + 1) = hmax v + 1 + i + 1 by omega]
  have := bit_succ (hmax v + 1 + i)
  linarith

theorem edge_ge {v : ℚ} (i : ℕ) : v + 1 ≤ Theorem6.edge v i := by
  rw [edge_bit]
  have := bit_le (show hmax v + 1 ≤ hmax v + 1 + i by omega)
  linarith

theorem grid_edge {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    EnxLimit.Grid (Theorem6.edge v n) (hmax v + 1 + n) := by
  rw [edge_bit]
  exact gSub (gAdd (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
    (gPow _ _ le_rfl)

theorem ref_lower (v : ℚ) (i : ℕ) :
    ref (Theorem6.edge v i) v i = v + 1 - bit (hmax v + 1 + i) := by
  have h1 := aff v (Theorem6.edge v (i + 1)) (Theorem6.edge v i) i
  rw [StrictCharts.affine_top] at h1
  have h2 := edge_diff v i
  have h3 := bit_succ (hmax v + 1 + i)
  linarith

private theorem grid_two {u : ℚ} {k : ℕ} (h : EnxLimit.Grid u (k + 1)) :
    EnxLimit.Grid (2 * u) k := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, by rw [pow_succ]; ring⟩

/-- The chart image of a point on grid k+1 is on grid k once the shell exponent is at most k. -/
theorem ref_grid {v x : ℚ} {i k : ℕ} (fv : IsFusible v) (gx : EnxLimit.Grid x (k + 1))
    (Jk : hmax v + 1 + i ≤ k) : EnxLimit.Grid (ref x v i) k := by
  rw [aff v (Theorem6.edge v i) x i, ref_lower]
  exact gAdd (gSub (gAdd (Splits.gridF fv (by omega)) (gOne _)) (gPow _ _ Jk))
    (grid_two (gSub gx (gUp (grid_edge fv i) (by omega))))

theorem next_le {y w : ℚ} (fy : IsFusible y) (fw : IsFusible w) (yw : y < w) :
    y + gapOf y ≤ w := by
  by_contra! h
  exact (succ_eq fy).2 w fw ⟨yw, h⟩

theorem cellR_ge (y : ℚ) (n : ℕ) : y + 1 ≤ cellR y n := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ) ^ n)
  unfold cellR
  linarith

theorem cellR_lt (y : ℚ) (n : ℕ) : cellR y n < y + gapOf y + 1 := by
  have : 0 < gapOf y / 2 ^ n := div_pos (gapOf_pos y) (by positivity)
  unfold cellR
  linarith

theorem cellR_zero (y : ℚ) : cellR y 0 = y + 1 := by
  unfold cellR; rw [pow_zero, div_one]; ring

theorem trace_succ {f x z : ℚ} {d : ℕ} (w : CellTrace f x (d + 1) z) :
    f ≤ x ∧ CellTrace f (T x) d z := by
  cases w with
  | step h r => exact ⟨h, r⟩

/-! ### (i) Strict-chart lift of cell visits -/

/-- Cells map to cells: ref(cellR y j − 1) = cellR (ref y) j − 1 when h(y) = h(ref y)+1.
The image cell has the same index, so its precision is one less. -/
theorem cellR_ref {v y y' : ℚ} {i : ℕ} (ry : ref y v i = y') (hy : hmax y = hmax y' + 1)
    (j : ℕ) : ref (cellR y j - 1) v i = cellR y' j - 1 := by
  have g := SE1.gap_half hy
  rw [aff v y _ i, ry]
  unfold cellR
  rw [g]
  ring

/-- **Conjugacy.** On the chart of base v, index i, the map t ↦ ref(t−1)+1 commutes with T at
every point t' of an image walk above a floor z'+1 with z' ≥ ref(lower edge), below v+2. -/
theorem T_conj {P v : ℚ} (ih : IH P) (fv : IsFusible v) (i : ℕ) {z' t t' : ℚ}
    (fz : IsFusible z') (zlo : ref (Theorem6.edge v i) v i ≤ z') (lo : z' + 1 ≤ t')
    (hi : t' < v + 2) (rt : ref (t - 1) v i = t' - 1) (tP : t - 1 < P) :
    ref (T t - 1) v i = T t' - 1 := by
  have t1 : 1 ≤ t' := by linarith [fz.nonneg]
  have iv' := strip_spec t1
  have Tt' := T_eq iv'
  generalize base t' = u' at iv' Tt'
  generalize idx t' = k at iv' Tt'
  obtain ⟨fu', -, -, -, l1, l2⟩ := iv'
  have l1' : u' + gapOf u' + 1 - gapOf u' / 2 ^ k ≤ t' := by
    have := l1; rwa [add_sub_cancel_left] at this
  have l2' : t' < u' + gapOf u' + 1 - gapOf u' / 2 ^ k / 2 := by
    have := l2; rwa [add_sub_cancel_left, pow_succ, ← div_div] at this
  have gk : gapOf u' / 2 ^ k ≤ gapOf u' :=
    div_le_self (gapOf_pos u').le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  have gk0 : 0 < gapOf u' / 2 ^ k := div_pos (gapOf_pos u') (by positivity)
  have u'le : u' + 1 ≤ t' := by linarith
  have zu : z' ≤ u' := by
    by_contra! h
    exact (succ_eq fu').2 z' fz ⟨h, by change z' < u' + gapOf u'; linarith⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t - 1 - (t' - 1 - u') / 2 := ⟨_, rfl⟩
  have ru : ref u v i = u' := by rw [aff v (t - 1) u i, rt, hu]; ring
  have Etop := StrictCharts.affine_top v i
  have ulo : Theorem6.edge v i ≤ u := by
    have := aff v (Theorem6.edge v i) u i; linarith
  have uhi : u < Theorem6.edge v (i + 1) := by
    have := aff v (Theorem6.edge v (i + 1)) u i; linarith
  have fu : IsFusible u := Theorem6.inverse_window fv ulo uhi
    (by change IsFusible (ref u v i); rw [ru]; exact fu')
  have uP : u < P := by linarith
  have hgood := (ih u fu uP v _ i (Theorem6.iv_of_edges fv ulo uhi)).2
  have hh : hmax u = hmax u' + 1 := by
    have e : partner v (S v) u i = u' := ru
    rw [e] at hgood; exact hgood
  have g := SE1.gap_half hh
  have q1 : (u + gapOf u - u) / 2 ^ k = gapOf u' / 2 ^ k / 2 := by
    rw [add_sub_cancel_left, g]; ring
  have q2 : (u + gapOf u - u) / 2 ^ (k + 1) = gapOf u' / 2 ^ k / 4 := by
    rw [add_sub_cancel_left, g, pow_succ]; ring
  have iv : InIv u (u + gapOf u) t k := by
    refine ⟨fu, (succ_eq fu).1, by linarith [gapOf_pos u], (succ_eq fu).2,
      Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · rw [q1, g]; linarith
    · rw [q2, g]; linarith
  rw [aff v (t - 1) _ i, rt, T_eq iv, Tt']
  unfold partner
  rw [g]
  linear_combination (-2) * hu

/-- **Lift of a walk.** An image trace above z'+1 (z' ≥ ref(lower edge)) starting below v+2
lifts through t ↦ ref⁻¹(t−1)+1 to a trace of the same length above z+1, z = ref⁻¹ z'. -/
theorem lift_trace {P v : ℚ} (ih : IH P) (fv : IsFusible v) (i : ℕ) {z z' : ℚ}
    (fz : IsFusible z') (zlo : ref (Theorem6.edge v i) v i ≤ z') (rz : ref z v i = z')
    {t' w' : ℚ} {d : ℕ} (tr : CellTrace (z' + 1) t' d w') :
    ∀ t w, t' < v + 2 → ref (t - 1) v i = t' - 1 → ref (w - 1) v i = w' - 1 → t - 1 < P →
      CellTrace (z + 1) t d w := by
  have zge : Theorem6.edge v i ≤ z := by
    have := aff v (Theorem6.edge v i) z i; linarith
  have lo1 : 1 ≤ Theorem6.edge v i := by
    have := edge_ge (v := v) i; linarith [fv.nonneg]
  induction tr with
  | nil x =>
    intro t w _ rt rw' _
    have : t = w := by have := aff v (t - 1) (w - 1) i; linarith
    subst this
    exact .nil _
  | @step x d0 z0 h _ ihr =>
    intro t w hx rt rw' tP
    have zt : z + 1 ≤ t := by have := aff v z (t - 1) i; linarith
    have x1 : 1 ≤ x := by linarith [fz.nonneg]
    have t1 : 1 ≤ t := by linarith
    exact .step zt (ihr (T t) w (by linarith [T_lt x1]) (T_conj ih fv i fz zlo h hx rt tP) rw'
      (by linarith [T_lt t1]))

/-- **Lifting a visit.** A visit at W in the closed chart (lower edge ≤ Y < W ≤ E) is the lift
of a visit at W' = ref W at one precision less: an image trace from cellR W' n' to cellR Y' m
gives a trace from cellR W n to cellR Y m of the same length, with h(Y) = h(Y')+1. -/
theorem lift_visit {P v : ℚ} (ih : IH P) (fv : IsFusible v) (i : ℕ) {W W' Y Y' : ℚ}
    (fW : IsFusible W) (fW' : IsFusible W') (fY' : IsFusible Y')
    (loY : Theorem6.edge v i ≤ Y) (YW : Y < W) (WE : W ≤ Theorem6.edge v (i + 1)) (WP : W ≤ P)
    (rW : ref W v i = W') (rY : ref Y v i = Y') {n n' d m : ℕ}
    (prec : hmax W' + 1 + n' + 1 = hmax W + 1 + n)
    (tr : CellTrace (Y' + 1) (cellR W' n') d (cellR Y' m)) :
    CellTrace (Y + 1) (cellR W n) d (cellR Y m) ∧ hmax Y = hmax Y' + 1 := by
  have YE : Y < Theorem6.edge v (i + 1) := YW.trans_le WE
  have YP : Y < P := YW.trans_le WP
  have fY : IsFusible Y := Theorem6.inverse_window fv loY YE
    (by change IsFusible (ref Y v i); rw [rY]; exact fY')
  have hg := (ih Y fY YP v _ i (Theorem6.iv_of_edges fv loY YE)).2
  have hY : hmax Y = hmax Y' + 1 := by
    have e : partner v (S v) Y i = Y' := rY
    rw [e] at hg; exact hg
  refine ⟨?_, hY⟩
  have Etop := StrictCharts.affine_top v i
  have W'top : W' ≤ v + 1 := by have := aff v (Theorem6.edge v (i + 1)) W i; linarith
  have YW' : Y' < W' := by have := aff v Y W i; linarith
  have zlo : ref (Theorem6.edge v i) v i ≤ Y' := by
    have := aff v (Theorem6.edge v i) Y i; linarith
  cases d with
  | zero =>
    exfalso
    have e := tr.at_end
    simp only [Function.iterate_zero, id] at e
    have := next_le fY' fW' YW'
    have c1 := cellR_ge W' n'
    have c2 := cellR_lt Y' m
    linarith
  | succ d =>
    obtain ⟨-, rest⟩ := trace_succ tr
    rw [T_cellR fW' n'] at rest
    have p0 : 0 < gapOf W' / 2 ^ n' := div_pos (gapOf_pos W') (by positivity)
    have p1 : 0 < gapOf W / 2 ^ n := div_pos (gapOf_pos W) (by positivity)
    have lifted := lift_trace ih fv i fY' zlo rY rest (T (cellR W n)) (cellR Y m)
      (by linarith) ?_ (cellR_ref rY hY m) (by rw [T_cellR fW n]; linarith)
    · exact .step (by linarith [cellR_ge W n]) lifted
    · rw [T_cellR fW n, aff v W _ i, rW, gap_div, gap_div,
        show hmax W + 1 + n = hmax W' + 1 + n' + 1 by omega, bit_succ]
      ring

/-! ### (ii)+(iii) The cap walk and the gains at a bottom -/

/-- A visit at a limit u departs once before reaching a lower point w on a grid at most one
finer than its precision: the arrival precision exceeds that of the visit. -/
theorem limit_step_visit {u w : ℚ} (fu : IsFusible u) (u0 : 0 < u) (ns : ¬ IsSucc u)
    (fw : IsFusible w) (n k : ℕ) (gw : EnxLimit.Grid w k) (hk : k ≤ hmax u + n + 2)
    (room : w + bit (hmax u + 1 + n) ≤ u) :
    ∃ d m, CellTrace (w + 1) (cellR u n) d (cellR w m) ∧
      hmax u + 1 + n + 1 ≤ hmax w + 1 + m := by
  have gu : EnxLimit.Grid u (hmax u + n + 1) := Splits.gridF fu (by omega)
  have fb := limit_sub_grid fu u0 ns gu
  have hb := sub_grid_unit_height fu n fb
  have eb : bit (hmax u + 1 + n) = 1 / 2 ^ (hmax u + n + 1) := by
    rw [show hmax u + 1 + n = hmax u + n + 1 by omega]
  have move : T (cellR u n) = cellR (u - 1 / 2 ^ (hmax u + n + 1)) 0 := by
    rw [T_cellR fu, cellR_zero, gap_div, eb]; ring
  obtain ⟨d, m, path, prec, -⟩ := grid_visit_trace fw fb fw.nonneg (by linarith) 0 k gw
    (by omega)
  refine ⟨d + 1, m, .step ?_ (by rw [move]; exact path), by omega⟩
  have := cellR_ge u n
  have : 0 < bit (hmax u + 1 + n) := bit_pos _
  linarith

private theorem grid_step_occupied' {x : ℚ} {k : ℕ} (fx : IsFusible x)
    (g : EnxLimit.Grid x k) (cap : k ≤ hmax x) : IsFusible (x + bit k) := by
  have gg := gAdd g (gPow k k le_rfl)
  have b : gapOf x ≤ bit k := bit_le (by omega : k ≤ hmax x + 1)
  exact Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg, bit_pos k])
    (by change x + bit k - bit k < x + gapOf x; linarith [gapOf_pos x])
    (by change x + gapOf x < x + bit k + bit k; linarith [bit_pos k])

/-- Rounding S v up to grid j: v + b_j is occupied for v on grid j ≤ h(v)+1. -/
theorem translate_fusible {v : ℚ} (fv : IsFusible v) {j : ℕ} (gv : EnxLimit.Grid v j)
    (jh : j ≤ hmax v + 1) : IsFusible (v + bit j) := by
  rcases jh.eq_or_lt with e | lt
  · rw [e]; exact (succ_eq fv).1
  · exact grid_step_occupied' fv gv (by omega)

/-- **The J−m′+1 gains.** From a visit at B ≥ v+b_{j0}+1 of precision K > j0 the walk visits
each limit translate v+b_j+1, j0 ≤ j ≤ h(v)+1, gaining one precision at each departure. -/
theorem translate_chain {v B : ℚ} (fv : IsFusible v) (fB : IsFusible B) (n j0 : ℕ)
    (gv : EnxLimit.Grid v j0) (startB : v + bit j0 + 1 ≤ B) (j0K : j0 + 1 ≤ hmax B + 1 + n) :
    ∀ t, j0 + t ≤ hmax v + 1 → ∃ d m,
      CellTrace (v + bit (j0 + t) + 1 + 1) (cellR B n) d (cellR (v + bit (j0 + t) + 1) m) ∧
        hmax B + 1 + n + t ≤ hmax (v + bit (j0 + t) + 1) + 1 + m := by
  have gridT : ∀ j, j0 ≤ j → EnxLimit.Grid (v + bit j + 1) j := fun j h =>
    gAdd (gAdd (gUp gv h) (gPow j j le_rfl)) (gOne j)
  have fT : ∀ j, j0 ≤ j → j ≤ hmax v + 1 → IsFusible (v + bit j) := fun j h h' =>
    translate_fusible fv (gUp gv h) h'
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Nat.add_zero] at h ⊢
    have ft := (Theorem6.add_one_limit (fT j0 le_rfl (by omega))).1
    obtain ⟨d, m, path, prec, -⟩ := grid_visit_trace ft fB ft.nonneg startB n j0
      (gridT j0 le_rfl) (by omega)
    exact ⟨d, m, path, by omega⟩
  | succ t ihc =>
    intro h
    rw [show j0 + (t + 1) = j0 + t + 1 by omega]
    obtain ⟨d, m, path, prec⟩ := ihc (by omega)
    have lu := Theorem6.add_one_limit (fT (j0 + t) (by omega) (by omega))
    have fw := (Theorem6.add_one_limit (fT (j0 + t + 1) (by omega) (by omega))).1
    have bs := bit_succ (j0 + t)
    have bl := bit_le (show j0 + t + 1 ≤ hmax (v + bit (j0 + t) + 1) + 1 + m by omega)
    obtain ⟨d2, m2, path2, prec2⟩ := limit_step_visit lu.1 lu.2.1 lu.2.2 fw m (j0 + t + 1)
      (gridT _ (by omega)) (by omega) (by linarith)
    exact ⟨d + d2, m2, (path.lower (by linarith [bit_pos (j0 + t + 1)])).append path2,
      by omega⟩

/-- **Cap walk with gains**. A visit at B ≥ v+b_{j0}+1 of precision K reaches the
cap E = edge v (i+1) at precision at least K + (h(v)+2−j0). -/
theorem cap_walk {v B : ℚ} (fv : IsFusible v) (v0 : 0 < v) (fB : IsFusible B) (i n j0 : ℕ)
    (gv : EnxLimit.Grid v j0) (j0h : j0 ≤ hmax v + 1) (startB : v + bit j0 + 1 ≤ B)
    (j0K : j0 + 1 ≤ hmax B + 1 + n)
    (room : hmax v + 1 + i + 1 ≤ hmax B + 1 + n + (hmax v + 1 - j0)) :
    ∃ d m, CellTrace (Theorem6.edge v (i + 1) + 1) (cellR B n) d
        (cellR (Theorem6.edge v (i + 1)) m) ∧
      hmax B + 1 + n + (hmax v + 2 - j0) ≤ hmax (Theorem6.edge v (i + 1)) + 1 + m := by
  obtain ⟨d, m, path, prec⟩ :=
    translate_chain fv fB n j0 gv startB j0K (hmax v + 1 - j0) (by omega)
  rw [show j0 + (hmax v + 1 - j0) = hmax v + 1 by omega] at path prec
  have lu := Theorem6.add_one_limit (succ_eq fv).1
  have fu : IsFusible (v + bit (hmax v + 1) + 1) := lu.1
  have fE := (Theorem6.edge_limit fv v0 (i + 1)).1
  have eE := edge_bit v (i + 1)
  have bl := bit_le (show hmax v + 1 + (i + 1) ≤ hmax (v + bit (hmax v + 1) + 1) + 1 + m by
    omega)
  obtain ⟨d2, m2, path2, prec2⟩ := limit_step_visit fu lu.2.1 lu.2.2 fE m (hmax v + 1 + (i + 1))
    (grid_edge fv (i + 1)) (by omega) (by rw [eE]; linarith)
  refine ⟨d + d2, m2, (path.lower ?_).append path2, by omega⟩
  rw [eE]
  linarith [bit_pos (hmax v + 1 + (i + 1))]

/-! ### Transport -/

/-- Induction on the lag s, over all a, B, N, m′ (the "induct on h(a) in image
coordinates"). -/
theorem transport_gen {P : ℚ} (ih : IH P) (b : OmegaBase) (nb : ℕ)
    (gb : EnxLimit.Grid b.val nb) :
    ∀ s : ℕ, ∀ {a B N : ℚ} {m' : ℕ}, IsFusible a → IsFusible B → b.val ≤ a → B ≤ P →
      OrderedOmegaDerivative b B → Projection b a s N → N ≤ B → EnxLimit.Grid a m' →
      EnxLimit.Grid B m' → S3Amplify.Transport B ((a + N) / 2) m' s nb := by
  intro s
  induction s with
  | zero =>
    intro a B N m' fa fB ba BP wB pr NB ga gB
    exact S3Transport.transport_aligned fB pr NB ga gb (Nat.zero_le _) (by simpa using ga)
  | succ s ihs =>
    intro a B N m' fa fB ba BP wB pr NB ga gB
    refine ⟨fun n L L1 Kh => ?_⟩
    have lag := pr.1
    have first := pr.2.1
    have form := pr.2.2.2.2.1
    have low : b.val + 1 ≤ a := by simpa using lag.2 0 (Nat.succ_pos _)
    have a1 : 1 ≤ a := by linarith [b.2.2]
    have iv := strip_spec a1
    have Tdef := T_eq iv
    have bv := (base_spec a1).2.2 _ b.2.1 (by linarith)
    generalize base a = v at iv Tdef bv
    generalize idx a = i at iv Tdef
    have fv : IsFusible v := iv.1
    have lo : Theorem6.edge v i ≤ a := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : a < Theorem6.edge v (i + 1) := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
    replace Tdef : T a = ref a v i := Tdef
    have v1a : v + 1 ≤ a := (edge_ge i).trans lo
    have v0 : 0 < v := by linarith [b.2.2]
    have aN : a < N := first.1
    have aP : a < P := by linarith
    have fTa : IsFusible (T a) := by
      have := (ih a fa aP v _ i iv).1; rw [Tdef]; exact this
    have Etop := StrictCharts.affine_top v i
    have rlo := ref_lower v i
    have bJ1 : bit (hmax v + 1 + i) < 1 := by
      have := bit_lt (show 0 < hmax v + 1 + i by omega); simpa using this
    have Ta_lt : T a < v + 1 := by
      have := aff v (Theorem6.edge v (i + 1)) a i; rw [Tdef]; linarith
    have Ta_gt : v < T a := by
      have := aff v (Theorem6.edge v i) a i; rw [Tdef]; linarith
    have fv1 : IsFusible (v + 1) := (Theorem6.add_one_limit fv).1
    have wv1 := orderedOmegaDerivative_translate b fv bv
    have bTa : b.val ≤ T a := bv.trans Ta_gt.le
    obtain ⟨s', N', pr', N'v⟩ := S3Project.projection ih b fTa bTa Ta_lt (by linarith) wv1
    have it : T^[s + 1] a = T^[s] (T a) := Function.iterate_succ_apply T s a
    have lagTa : Lag b (T a) s := by
      refine ⟨by rw [← it]; exact lag.1, fun j hj => ?_⟩
      have := lag.2 (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    obtain rfl : s' = s := S3Project.Lag.unique pr'.1 lagTa
    have form' := pr'.2.2.2.2.1
    have fY1 : IsFusible ((T a + N') / 2) := pr'.2.2.2.2.2.1
    have NN : N - a = (N' - T a) / 2 := by
      rw [form, form', it, pow_succ]; ring
    have rY : ref ((a + N) / 2) v i = (T a + N') / 2 := by
      rw [aff v a _ i, ← Tdef]; linarith
    have wE := orderedOmegaDerivative_bottom b (i + 1) fv bv
    have NE : N ≤ Theorem6.edge v (i + 1) := first.2.2 _ hi wE
    have loY : Theorem6.edge v i ≤ (a + N) / 2 := by linarith
    have gLo := grid_edge fv i
    have eDiff := edge_diff v i
    have bJ := bit_succ (hmax v + 1 + i)
    have bJp := bit_pos (hmax v + 1 + i + 1)
    rcases lt_or_ge B (Theorem6.edge v (i + 1)) with BE | EB
    · -- the witness lies in the chart of a: lift the image visit at ref B
      have Jm : hmax v + 1 + i + 1 ≤ m' := by
        by_contra! h
        have h2 : Theorem6.edge v i + bit (hmax v + 1 + i) ≤ B :=
          gStep gLo (gUp gB (by omega)) (by linarith)
        linarith
      have loB : Theorem6.edge v i < B := by linarith
      have stB := (orderedOmegaDerivative_window_iff b ih fv loB BE BP).mp wB
      have fW' : IsFusible (ref B v i) := (stB.infinite 0).fusible
      have W'top : ref B v i < v + 1 := by
        have := aff v (Theorem6.edge v (i + 1)) B i; linarith
      have TaW' : T a < ref B v i := by have := aff v a B i; rw [Tdef]; linarith
      have N'W' : N' ≤ ref B v i := pr'.2.1.2.2 _ TaW' stB
      have cf := StrictCharts.closed_fusion loB.le BE.le
      have tree := FusH.fuse _ _ _ _ (fusH_hmax (Splits.sj_fus fv (i + 1)).1) (fusH_hmax fW') cf.1
      rw [cf.2] at tree
      have hB := le_hmax tree
      have hBW : hmax (ref B v i) + 1 ≤ hmax B := by
        have := le_max_right (hmax (Splits.sj v (i + 1))) (hmax (ref B v i)); omega
      have gm : m' - 1 + 1 = m' := by omega
      have gTa : EnxLimit.Grid (T a) (m' - 1) := by
        rw [Tdef]; exact ref_grid fv (by rw [gm]; exact ga) (by omega)
      have gW' : EnxLimit.Grid (ref B v i) (m' - 1) :=
        ref_grid fv (by rw [gm]; exact gB) (by omega)
      obtain ⟨d, m, tr, p1, p2⟩ := (ihs fTa fW' bTa (by linarith) stB pr' N'W' gTa gW').reach
        (hmax B + n - hmax (ref B v i) - 1) L L1 (by omega)
      obtain ⟨tr', hY'⟩ := lift_visit ih fv i fB fW' fY1 loY (by linarith) BE.le BP rfl rY
        (n := n) (by omega) tr
      exact ⟨d, m, tr', by omega, by omega⟩
    · -- the witness is at or above the cap: walk to E, then lift the image visit at v+1
      have fE := (Theorem6.edge_limit fv v0 (i + 1)).1
      have hE : hmax (v + 1) + 1 ≤ hmax (Theorem6.edge v (i + 1)) := by
        have cf := StrictCharts.closed_fusion (a := v) (i := i)
          (x := Theorem6.edge v (i + 1)) (by linarith) le_rfl
        rw [Etop] at cf
        have tree := FusH.fuse _ _ _ _ (fusH_hmax (Splits.sj_fus fv (i + 1)).1) (fusH_hmax fv1)
          cf.1
        rw [cf.2] at tree
        have := le_hmax tree
        have := le_max_right (hmax (Splits.sj v (i + 1))) (hmax (v + 1))
        omega
      obtain ⟨M, dE, mE, trE, gM1, gM2, pE, pK⟩ : ∃ M dE mE,
          CellTrace (Theorem6.edge v (i + 1) + 1) (cellR B n) dE
            (cellR (Theorem6.edge v (i + 1)) mE) ∧
          m' ≤ M + 1 ∧ hmax v + 1 + i ≤ M ∧
          M + L + 1 ≤ hmax (Theorem6.edge v (i + 1)) + 1 + mE ∧
          hmax B + 1 + n ≤ hmax (Theorem6.edge v (i + 1)) + 1 + mE := by
        rcases lt_or_ge (hmax v + 1 + i) m' with Jlt | mJ
        · -- aligned at this step (J < m'): one grid visit to the cap
          obtain ⟨d, m, tr, p, -⟩ := grid_visit_trace fE fB fE.nonneg EB n (hmax v + 1 + (i + 1))
            (grid_edge fv (i + 1)) (by omega)
          exact ⟨m' - 1, d, m, tr, by omega, by omega, by omega, by omega⟩
        · -- a is a bottom (J ≥ m'): the J−m'+1 gains
          have alo : a = Theorem6.edge v i := by
            by_contra hne
            have lt : Theorem6.edge v i < a := lt_of_le_of_ne lo (Ne.symm hne)
            have h2 : Theorem6.edge v i + bit (hmax v + 1 + i) ≤ a := gStep gLo (gUp ga mJ) lt
            linarith
          have aB : a < B := by linarith
          have step := gStep ga gB aB
          rcases Nat.eq_zero_or_pos i with i0 | ipos
          · -- index zero: a = v+1, translates v+1+b_j for m' ≤ j ≤ J = h(v)+1
            subst i0
            have av : a = v + 1 := by rw [alo, Theorem6.edge_zero]
            have gv : EnxLimit.Grid v m' := by
              have := gSub ga (gOne m'); rwa [av, add_sub_cancel_right] at this
            have startB : v + bit m' + 1 ≤ B := by
              have : a + bit m' ≤ B := step
              linarith
            obtain ⟨d, m, tr, p⟩ := cap_walk fv v0 fB 0 n m' gv (by omega) startB (by omega)
              (by omega)
            exact ⟨hmax v + 1 + 0, d, m, tr, by omega, le_rfl, by omega, by omega⟩
          · -- positive index: J = m', one departure at the translate S v + 1
            have mge : hmax v + 1 + i ≤ m' := by
              by_contra! h
              have gl : EnxLimit.Grid (Theorem6.edge v i) (hmax v + i) := by
                rw [← alo]; exact gUp ga (by omega)
              have gs : EnxLimit.Grid (v + bit (hmax v + 1) + 1) (hmax v + i) :=
                gAdd (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _)
              have hd := gSub gs gl
              rw [edge_bit, show v + bit (hmax v + 1) + 1 -
                  (v + bit (hmax v + 1) + 1 - bit (hmax v + 1 + i)) = bit (hmax v + 1 + i) by ring,
                show hmax v + 1 + i = hmax v + i + 1 by omega] at hd
              exact Splits.not_grid_half _ hd
            have startB : v + bit (hmax v + 1) + 1 ≤ B := by
              have h2 : Theorem6.edge v i + bit (hmax v + 1 + i) ≤ B :=
                gStep gLo (gUp gB mJ) (by linarith)
              have := edge_bit v i
              linarith
            obtain ⟨d, m, tr, p⟩ := cap_walk fv v0 fB i n (hmax v + 1)
              (Splits.gridF fv (by omega)) le_rfl startB (by omega) (by omega)
            exact ⟨hmax v + 1 + i, d, m, tr, by omega, le_rfl, by omega, by omega⟩
      have gTa : EnxLimit.Grid (T a) M := by
        rw [Tdef]; exact ref_grid fv (gUp ga gM1) gM2
      have gv1 : EnxLimit.Grid (v + 1) M := gAdd (Splits.gridF fv (by omega)) (gOne _)
      obtain ⟨d, m, tr, p1, p2⟩ := (ihs fTa fv1 bTa (by linarith) wv1 pr' N'v gTa gv1).reach
        (hmax (Theorem6.edge v (i + 1)) + mE - hmax (v + 1) - 1) L L1 (by omega)
      obtain ⟨tr', hY'⟩ := lift_visit ih fv i fE fv1 fY1 loY (by linarith) le_rfl
        (by linarith) Etop rY (n := mE) (by omega) tr
      exact ⟨dE + d, m, (trE.lower (by linarith)).append tr', by omega, by omega⟩

/-- **Transport, unrestricted**. If a ≥ b ≥ 1 and a witness B > a of
stage at least b (B ≤ P, at or above the first witness N) are on a common grid m′, a visit at
B with K ≥ m′+L′ and L′ ≥ ν(b)+1 reaches Y = (a+N)/2 with precision at least s+L′, and
at least K. No alignment of the lag orbit is assumed: bottoms on it are allowed. -/
theorem transport {P : ℚ} (ih : IH P) (b : OmegaBase) {a B N : ℚ} {s m' nb : ℕ}
    (fa : IsFusible a) (fB : IsFusible B) (ba : b.val ≤ a) (BP : B ≤ P)
    (wB : OrderedOmegaDerivative b B) (pr : Projection b a s N) (NB : N ≤ B)
    (ga : EnxLimit.Grid a m') (gB : EnxLimit.Grid B m') (gb : EnxLimit.Grid b.val nb) :
    S3Amplify.Transport B ((a + N) / 2) m' s nb :=
  transport_gen ih b nb gb s fa fB ba BP wB pr NB ga gB

end

#print axioms T_conj
#print axioms lift_trace
#print axioms cellR_ref
#print axioms lift_visit
#print axioms limit_step_visit
#print axioms translate_chain
#print axioms cap_walk
#print axioms transport_gen
#print axioms transport

end FusibleNumber.TheoremC.HeightBridge.EB.BottomTransport
