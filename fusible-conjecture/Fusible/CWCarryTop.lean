-- `CWCarryTop` derives `ColumnWalkCore.CarryTop` from `HeadSingle` and `HeadDouble`.
module

public import Fusible.ColumnWalkCore

@[expose] public section

/-! **The head v in carry.** `ColumnWalkCore.CarryTop` is proved from the two
moves started at the prepended head, the cell over v: `HeadSingle`
(one lowering, at the head) and `HeadDouble` (two
lowerings, at the head).

Proved here, from the compiled `T_cellR` (the step out of a cell over v):
* a head state on a column `k ≤ M` visits the cell over v at index n, so `K = M`;
  on column M this forces `τ = −1 − j_A − j_B`, hence `e_M = 0` and `j_A = j_B = 0`;
* the `M+1` head: `R_{M+1} = R_0 + b_{M+1} = v+1−b_{M+1}` is one step from the cell over v at
  index n+1, which restores τ and adds one to both margins;
* "Spend one" at the head (row 1 0 0, at M−1);
* turning a move made from the head cell into a visit from `R_{k+1}`: a positive elapsed time
  gives a real visit (`trace_split`); elapsed time zero leaves the walk at the head cell,
  which by cell injectivity is again the head v (allowed at column M) and impossible after M
  by the τ count.
Nothing of ColumnWalkCore is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-! ## Named inputs: the two moves started at the head cell over v -/

/-- **Single step at the head.** `Single` with
the walk started at the head, the cell over v at index q, and the visit at v itself at time 0:
one lowering between columns k and k+1 gives a real visit at column k+1 (from the same
head cell) at level one, with τ larger by one. -/
def HeadSingle : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k q : ℕ}, Integration.Local P v X V r n D l H →
  hmax v + n ≤ k → k ≤ ColumnWalkCore.M v n → k < D →
  ColumnWalkCore.roof (V - bit H) (k+1) + ColumnWalkCore.roof (X + bit H) (k+1) + bit (k+1) =
    ColumnWalkCore.roof (V - bit H) k + ColumnWalkCore.roof (X + bit H) k →
  ∀ st : ColumnWalkCore.State P v X V H k (cellR v q), st.Y = v → st.d0 = 0 → st.Level 1 →
  ∃ st' : ColumnWalkCore.State P v X V H (k+1) (cellR v q),
    st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- **Double step at the head.**
`Double` with the walk started at the head cell over v and the visit at v at time 0: two
lowerings give a real visit at column k+1 at the same level `e ∈ {0,1}`, τ larger by one. -/
def HeadDouble : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k q : ℕ}, Integration.Local P v X V r n D l H →
  hmax v + n ≤ k → k ≤ ColumnWalkCore.M v n → k < D →
  ColumnWalkCore.roof (V - bit H) (k+1) + ColumnWalkCore.roof (X + bit H) (k+1) +
    2 * bit (k+1) = ColumnWalkCore.roof (V - bit H) k + ColumnWalkCore.roof (X + bit H) k →
  ∀ (st : ColumnWalkCore.State P v X V H k (cellR v q)) (e : ℤ), 0 ≤ e → e ≤ 1 →
    st.Y = v → st.d0 = 0 → st.Level e →
  ∃ st' : ColumnWalkCore.State P v X V H (k+1) (cellR v q),
    st'.Real ∧ st'.Level e ∧ st.τ + 1 ≤ st'.τ

/-! ## Cells over v -/

theorem bit_inj {a b : ℕ} (h : bit a = bit b) : a = b := by
  rw [ColumnWalkCore.bit_eq, ColumnWalkCore.bit_eq] at h
  rw [one_div, one_div, inv_inj] at h
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h : 2 ^ a = 2 ^ b)

theorem gap_div (v : ℚ) (q : ℕ) : gapOf v / 2 ^ q = bit (hmax v + q + 1) := by
  unfold gapOf
  rw [ColumnWalkCore.bit_eq, div_div, ← pow_add, show hmax v + 1 + q = hmax v + q + 1 by omega]

/-- One step out of the cell over v at index q (`T_cellR`): `v + 1 − b_{h(v)+q+1}`. -/
theorem T_head {v : ℚ} (fv : IsFusible v) (q : ℕ) : T (cellR v q) = v + 1 - bit (hmax v + q + 1) := by
  rw [T_cellR fv, gap_div]

theorem cell_ge {v : ℚ} (q : ℕ) : v + 1 ≤ cellR v q := by
  have g0 := gapOf_pos v
  have : gapOf v / 2 ^ q ≤ gapOf v := div_le_self g0.le (one_le_pow₀ (by norm_num))
  unfold cellR; linarith

/-- Distinct occupied points have distinct cells: `cellR y i = cellR w j` forces `y = w`, `i = j`. -/
theorem cell_inj {y w : ℚ} {i j : ℕ} (fy : IsFusible y) (fw : IsFusible w)
    (e : cellR y i = cellR w j) : y = w ∧ i = j := by
  have t := congrArg T e
  rw [T_cellR fy, T_cellR fw] at t
  have gy : gapOf y = gapOf w := by unfold cellR at e; linarith
  have hh : hmax y = hmax w := by
    have : bit (hmax y + 1) = bit (hmax w + 1) := by
      rw [ColumnWalkCore.bit_eq, ColumnWalkCore.bit_eq]; exact gy
    have := bit_inj this; omega
  obtain ⟨U, hU⟩ := ColumnWalkCore.grid_int (Splits.gridF fy (le_refl (hmax y)))
  obtain ⟨W, hW⟩ := ColumnWalkCore.grid_int (Splits.gridF fw (le_of_eq hh.symm))
  have dy : y - w = gapOf y / 2 ^ i - gapOf y / 2 ^ j := by rw [gy] at t ⊢; linarith
  have p0 : (0:ℚ) < 2 ^ hmax y := by positivity
  have key : ((U - W : ℤ) : ℚ) = (1 / 2 ^ i - 1 / 2 ^ j) / 2 := by
    push_cast
    rw [← hU, ← hW, ← sub_mul, dy]
    have hg : gapOf y = 1 / (2 * 2 ^ hmax y) := by unfold gapOf; rw [pow_succ]; ring
    rw [hg]
    field_simp
  have bi : (0:ℚ) < 1 / 2 ^ i ∧ (1:ℚ) / 2 ^ i ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
  have bj : (0:ℚ) < 1 / 2 ^ j ∧ (1:ℚ) / 2 ^ j ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
  have lo : ((U - W : ℤ) : ℚ) < 1 := by rw [key]; linarith [bi.1, bi.2, bj.1, bj.2]
  have hi : (-1 : ℚ) < ((U - W : ℤ) : ℚ) := by rw [key]; linarith [bi.1, bi.2, bj.1, bj.2]
  have l1 : U - W < 1 := by exact_mod_cast lo
  have l2 : -1 < U - W := by exact_mod_cast hi
  have UW : U = W := by omega
  have yw : y = w := by
    have : y * 2 ^ hmax y = w * 2 ^ hmax y := by rw [hU, hW, UW]
    exact mul_right_cancel₀ p0.ne' this
  refine ⟨yw, ?_⟩
  subst yw
  have : bit (hmax y + i + 1) = bit (hmax y + j + 1) := by
    rw [← gap_div, ← gap_div]; linarith
  have := bit_inj this; omega

/-! ## Head states -/

section Head
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- Before and at M the walk start is `R₀ = v+1−b_M`. -/
theorem refAt_head (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (kM : k ≤ ColumnWalkCore.M v n) : ColumnWalkCore.refAt v r n k = v + 1 - bit (ColumnWalkCore.M v n) := by
  have R0e : ColumnWalkCore.R0 v n = v + 1 - bit (ColumnWalkCore.M v n) := by
    unfold ColumnWalkCore.R0; rw [ColumnWalkCore.width_bit]
  rcases Nat.lt_or_ge k (ColumnWalkCore.M v n) with h | h
  · unfold ColumnWalkCore.refAt; rw [if_neg (by omega), R0e]
  · have kM' : k = ColumnWalkCore.M v n := by omega
    subst kM'
    obtain ⟨z, -, e, zM⟩ := ColumnWalkCore.ref_drop data (ColumnWalkCore.M v n - 1)
    have z0 : z = 0 := zM (by unfold ColumnWalkCore.M; omega)
    subst z0
    have hM : ColumnWalkCore.M v n - 1 + 1 = ColumnWalkCore.M v n := by
      unfold ColumnWalkCore.M; omega
    rw [hM] at e
    rw [e]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    unfold ColumnWalkCore.refAt; rw [if_neg (by unfold ColumnWalkCore.M; omega), R0e]

/-- A head state visits the cell over v, one step before its walk start. -/
theorem head_cell {k : ℕ} {R : ℚ} (st : ColumnWalkCore.State P v X V H k R) (tp : st.Top) :
    ∃ kk : ℕ, st.K = hmax v + 1 + kk ∧ CellTrace 2 (cellR v kk) 1 R := by
  obtain ⟨Yv, d0e⟩ := tp
  have Yv' : (st.cA.core + st.N) / 2 = v := Yv
  obtain ⟨x0, h, d, q, kk, t1, t2, hK, hd, hh⟩ := st.visit
  rw [Yv'] at t2 hK
  refine ⟨kk, hK, ?_⟩
  rw [d0e] at hd
  rcases hh with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · have d0 : d = 0 := by omega
    subst d0
    have e := t2.at_end
    rw [Function.iterate_zero_apply] at e
    rw [← e]; exact t1
  · have d1 : d = 1 := by omega
    subst d1
    simpa using ColumnWalkCore.trace_split t2 t1 (by norm_num)

/-- On a column `k ≤ M` the head is the cell over v at index n, so `K = M`. -/
theorem head_K (data : Integration.Local P v X V r n D l H) {k : ℕ} (kM : k ≤ ColumnWalkCore.M v n)
    (st : ColumnWalkCore.State P v X V H k (ColumnWalkCore.refAt v r n k)) (tp : st.Top) :
    st.K = ColumnWalkCore.M v n ∧ CellTrace 2 (cellR v n) 1 (ColumnWalkCore.refAt v r n k) := by
  obtain ⟨kk, hK, tr⟩ := head_cell st tp
  have e := tr.at_end
  simp only [Function.iterate_one] at e
  rw [T_head data.fv, refAt_head data kM] at e
  have : hmax v + kk + 1 = ColumnWalkCore.M v n := bit_inj (by linarith)
  have kkn : kk = n := by unfold ColumnWalkCore.M at this; omega
  subst kkn
  exact ⟨hK, tr⟩

end Head

/-! ## Changing the visit of a state (same roofs, cores and projection) -/

section Revisit
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- The same roofs, cores, order and projection, with another visit of the same Y. -/
def revisit (st : ColumnWalkCore.State P v X V H k R) (R' : ℚ) (K' : ℕ) (d0' : ℤ)
    (w : ColumnWalkCore.Visit v R' ((st.cA.core + st.N) / 2) K' d0') :
    ColumnWalkCore.State P v X V H k R' where
  A := st.A
  B := st.B
  sides := st.sides
  cA := st.cA
  cB := st.cB
  order := st.order
  s := st.s
  N := st.N
  proj := st.proj
  K := K'
  d0 := d0'
  visit := w

variable (st : ColumnWalkCore.State P v X V H k R) (R' : ℚ) (K' : ℕ) (d0' : ℤ)
  (w : ColumnWalkCore.Visit v R' ((st.cA.core + st.N) / 2) K' d0')

theorem revisit_A0 : (revisit st R' K' d0' w).A0 = st.A0 + ((K' : ℤ) - st.K) := by
  show (K' : ℤ) - (S3Core.clock k st.cA.p st.cA.i : ℕ) - st.cB.j =
    (st.K : ℤ) - (S3Core.clock k st.cA.p st.cA.i : ℕ) - st.cB.j + ((K' : ℤ) - st.K)
  ring

theorem revisit_B0 : (revisit st R' K' d0' w).B0 = st.B0 + ((K' : ℤ) - st.K) := by
  show (K' : ℤ) - st.s - (S3Core.clock k st.cB.p st.cB.i : ℕ) - st.cA.j =
    (st.K : ℤ) - st.s - (S3Core.clock k st.cB.p st.cB.i : ℕ) - st.cA.j + ((K' : ℤ) - st.K)
  ring

theorem revisit_τ :
    (revisit st R' K' d0' w).τ = st.τ + ((K' : ℤ) - st.K) + (d0' - st.d0) := by
  show d0' + (K' : ℤ) - k - st.cA.j - st.cB.j =
    st.d0 + (st.K : ℤ) - k - st.cA.j - st.cB.j + ((K' : ℤ) - st.K) + (d0' - st.d0)
  ring

theorem revisit_level {e t : ℤ} (h : st.Level e) (hK : (K' : ℤ) = st.K + t) :
    (revisit st R' K' d0' w).Level (e + t) := by
  unfold ColumnWalkCore.State.Level at *
  rw [revisit_A0, revisit_B0, hK]
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)

end Revisit

section Moves
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- The midpoint Y of a state is occupied (10). -/
theorem fusY (st : ColumnWalkCore.State P v X V H k R) : IsFusible st.Y :=
  st.proj.2.2.2.2.2.1

/-- The state restarted at the head cell over v at index kk, at time 0. -/
def atHead (st : ColumnWalkCore.State P v X V H k R) (Yv : st.Y = v) (kk : ℕ) :
    ColumnWalkCore.State P v X V H k (cellR v kk) :=
  revisit st (cellR v kk) (hmax v + 1 + kk) 0 (by
    have Yv' : (st.cA.core + st.N) / 2 = v := Yv
    rw [Yv']
    exact ⟨cellR v kk, 0, 0, 0, kk, .nil _, .nil _, rfl, by simp, Or.inl rfl⟩)

theorem atHead_level (st : ColumnWalkCore.State P v X V H k R) (Yv : st.Y = v) (kk : ℕ) {e t : ℤ}
    (h : st.Level e) (hK : ((hmax v + 1 + kk : ℕ) : ℤ) = st.K + t) :
    (atHead st Yv kk).Level (e + t) := by
  unfold atHead; exact revisit_level st _ _ _ _ h hK

theorem atHead_τ (st : ColumnWalkCore.State P v X V H k R) (Yv : st.Y = v) (kk : ℕ) :
    (atHead st Yv kk).τ = st.τ + (((hmax v + 1 + kk : ℕ) : ℤ) - st.K) + (0 - st.d0) := by
  unfold atHead; exact revisit_τ st _ _ _ _

/-- **From the head cell to the walk start.** A state reached by a
walk from the head cell, one step before R, is a state at R with the same level and τ less by
one: a real visit if the walk left the head cell, otherwise the head v again at time −1. -/
theorem toRef {kk : ℕ} (fv : IsFusible v) (tr : CellTrace 2 (cellR v kk) 1 R)
    (st : ColumnWalkCore.State P v X V H k (cellR v kk)) (re : st.Real) :
    ∃ st' : ColumnWalkCore.State P v X V H k R, (∀ e, st.Level e → st'.Level e) ∧
      st'.τ = st.τ - 1 ∧ (st'.Real ∨ (st'.Top ∧ st'.K = hmax v + 1 + kk)) := by
  obtain ⟨d, kk', t, hK, hd⟩ := ColumnWalkCore.Visit.real st.visit re
  have lev : ∀ (K' : ℕ) (d0' : ℤ) (w : ColumnWalkCore.Visit v R ((st.cA.core + st.N) / 2) K' d0'),
      K' = st.K → ∀ e, st.Level e → (revisit st R K' d0' w).Level e := by
    intro K' d0' w hK' e h
    have := revisit_level st R K' d0' w (t := 0) h (by rw [hK']; ring)
    simpa using this
  rcases Nat.eq_zero_or_pos d with rfl | dpos
  · -- the walk is still at the head cell: the head v again
    have e := t.at_end
    rw [Function.iterate_zero_apply] at e
    obtain ⟨Yv, kke⟩ := cell_inj (fusY st) fv e.symm
    have w : ColumnWalkCore.Visit v R ((st.cA.core + st.N) / 2) st.K (-1) :=
      ⟨cellR v kk, 1, 0, kk, kk', tr, t, hK, by simp,
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    refine ⟨revisit st R st.K (-1) w, lev _ _ w rfl, ?_, Or.inr ⟨⟨Yv, rfl⟩, ?_⟩⟩
    · rw [revisit_τ, hd]; omega
    · show st.K = hmax v + 1 + kk
      have Yv' : (st.cA.core + st.N) / 2 = v := Yv
      rw [hK, kke, Yv']
  · -- the walk left the head cell: a real visit from R
    have t' := ColumnWalkCore.trace_split tr t dpos
    have w : ColumnWalkCore.Visit v R ((st.cA.core + st.N) / 2) st.K ((d : ℤ) - 1) :=
      ⟨R, 0, d - 1, 0, kk', .nil _, t', hK, by omega, Or.inl rfl⟩
    refine ⟨revisit st R st.K ((d : ℤ) - 1) w, lev _ _ w rfl, ?_, Or.inl ?_⟩
    · rw [revisit_τ, hd]; ring
    · show (0 : ℤ) ≤ (d : ℤ) - 1
      omega

theorem tau_eq {k' : ℕ} (st : ColumnWalkCore.State P v X V H k' R) :
    st.τ = st.d0 + st.K - k' - st.cA.j - st.cB.j := rfl

end Moves

/-! ## CarryTop -/

/-- **CarryTop proved from the two head moves.** From the head v at time −1 on
a column `M−1 ≤ k ≤ M` before D, at level `e_k` with `τ ≥ e_k − 1`, the next column is reached
at level `e_{k+1}` in the carry-phase invariant. At M−1: spend one, one move or two moves. At M: `K = M` forces `e_M = 0`; a zero reference bit gives two moves, a one
uses the `M+1` head `R_{M+1} = v+1−b_{M+1}` and one or two moves. -/
theorem carryTop (hs : HeadSingle) (hd : HeadDouble) : ColumnWalkCore.CarryTop := by
  intro P v X V r n D l H k data hk kD kM st e e' he he' tp lv tm
  have k0k : ColumnWalkCore.k0 v n D ≤ k := by unfold ColumnWalkCore.k0; omega
  have Dl := data.start
  obtain ⟨e1, e11, he1⟩ := ColumnWalkCore.carry_val data k0k (by omega)
  obtain ⟨e2, e21, he2⟩ := ColumnWalkCore.carry_val data (k := k+1)
    (by unfold ColumnWalkCore.k0 at k0k ⊢; omega) (by omega)
  have ee : e = (e1 : ℤ) := by exact_mod_cast he.trans he1
  have ee' : e' = (e2 : ℤ) := by exact_mod_cast he'.trans he2
  subst ee ee'
  obtain ⟨δF, δF1, hF⟩ := ColumnWalkCore.roof_drop (V - bit H) k
  obtain ⟨δg, δg1, hg⟩ := ColumnWalkCore.roof_drop (X + bit H) k
  obtain ⟨z, z1, hz, zM⟩ := ColumnWalkCore.ref_drop data k
  have hid := ColumnWalkCore.carry_step he1 he2 hF hg hz
  obtain ⟨KM, tr⟩ := head_K data kM st tp
  have τe := tau_eq st
  rw [tp.2, KM] at τe
  have hMd : ColumnWalkCore.M v n = hmax v + 1 + n := rfl
  have Yv : st.Y = v := tp.1
  rcases (show k + 1 = ColumnWalkCore.M v n ∨ k = ColumnWalkCore.M v n by
      unfold ColumnWalkCore.M at kM ⊢; omega) with kM1 | kM0
  · -- column M−1: the reference holds (z = 0)
    have z0 : z = 0 := zM (by omega)
    subst z0
    have hR : ColumnWalkCore.refAt v r n (k+1) = ColumnWalkCore.refAt v r n k := by
      rw [hz]; simp
    rw [hR]
    rcases (show (e1 = 1 ∧ e2 = 0) ∨ (e1 = 1 ∧ e2 = 1) ∨ (e1 = 0 ∧ e2 = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- e = 1, e' = 0: no lowering ("Spend one" at the head)
      have d1 : δF = 0 := by omega
      have d2 : δg = 0 := by omega
      subst d1 d2
      have hF' : ColumnWalkCore.roof (V - bit H) (k+1) = ColumnWalkCore.roof (V - bit H) k := by
        simpa using hF
      have hg' : ColumnWalkCore.roof (X + bit H) (k+1) = ColumnWalkCore.roof (X + bit H) k := by
        simpa using hg
      refine ⟨st.spend hF' hg', ?_, Or.inr (Or.inr ⟨⟨tp.1, tp.2⟩, by omega, ?_⟩)⟩
      · simpa using ColumnWalkCore.spend_level st hF' hg' lv
      · rw [ColumnWalkCore.spend_τ]; omega
    · -- e = 1, e' = 1: one lowering from the head
      obtain ⟨st'', re'', lv'', tm''⟩ := hs data hk kM kD
        (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
        (atHead st Yv n) Yv rfl
        (by simpa using atHead_level st Yv n (t := 0) lv (by rw [KM]; omega))
      obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr st'' re''
      have t0 : (atHead st Yv n).τ = st.τ + 1 := by
        rw [atHead_τ, KM, tp.2]; omega
      refine ⟨st', by simpa using lv' 1 lv'', ?_⟩
      rcases rt with re' | ⟨tp', -⟩
      · exact Or.inl ⟨re', by omega⟩
      · exact Or.inr (Or.inr ⟨tp', by omega, by omega⟩)
    · -- e = 0, e' = 0: two lowerings from the head, even from τ = −1
      have d1 : δF = 1 := by omega
      have d2 : δg = 1 := by omega
      subst d1 d2
      obtain ⟨st'', re'', lv'', tm''⟩ := hd data hk kM kD
        (by rw [hF, hg]; push_cast; ring) (atHead st Yv n) 0 le_rfl zero_le_one Yv rfl
        (by simpa using atHead_level st Yv n (t := 0) lv (by rw [KM]; omega))
      obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr st'' re''
      have t0 : (atHead st Yv n).τ = st.τ + 1 := by
        rw [atHead_τ, KM, tp.2]; omega
      refine ⟨st', by simpa using lv' 0 lv'', ?_⟩
      rcases rt with re' | ⟨tp', -⟩
      · exact Or.inl ⟨re', by omega⟩
      · exact Or.inr (Or.inr ⟨tp', by omega, by omega⟩)
  · -- column M: K = M gives τ = −1 − j_A − j_B, hence e_M = 0 and j_A = j_B = 0
    have e10 : e1 = 0 := by omega
    have jA0 : st.cA.j = 0 := by omega
    have jB0 : st.cB.j = 0 := by omega
    subst e10
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · -- zero reference bit: two lowerings, a real visit
      have d1 : δF = 1 := by omega
      have d2 : δg = 1 := by omega
      have e20 : e2 = 0 := by omega
      subst d1 d2 e20
      have hR : ColumnWalkCore.refAt v r n (k+1) = ColumnWalkCore.refAt v r n k := by
        rw [hz]; simp
      rw [hR]
      obtain ⟨st'', re'', lv'', tm''⟩ := hd data hk kM kD
        (by rw [hF, hg]; push_cast; ring) (atHead st Yv n) 0 le_rfl zero_le_one Yv rfl
        (by simpa using atHead_level st Yv n (t := 0) lv (by rw [KM]; omega))
      obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr st'' re''
      have t0 : (atHead st Yv n).τ = st.τ + 1 := by
        rw [atHead_τ, KM, tp.2]; omega
      refine ⟨st', by simpa using lv' 0 lv'', Or.inl ⟨?_, by omega⟩⟩
      rcases rt with re' | ⟨tp', hK'⟩
      · exact re'
      · exfalso
        have := tau_eq st'
        rw [tp'.2, hK'] at this
        omega
    · -- reference bit one: the M+1 head R_{M+1} = v+1−b_{M+1}
      have hb : bit k = 2 * bit (k+1) := by rw [Theorem6.bit_succ]; ring
      have eT : T (cellR v (n+1)) = ColumnWalkCore.refAt v r n (k+1) := by
        rw [T_head data.fv, hz, refAt_head data kM, ← kM0, hb]
        simp only [Nat.cast_one, one_mul]
        rw [show hmax v + (n + 1) + 1 = k + 1 by omega]
        ring
      have two : (2 : ℚ) ≤ cellR v (n+1) := by linarith [cell_ge (v := v) (n+1), data.band]
      have tr1 : CellTrace 2 (cellR v (n+1)) 1 (ColumnWalkCore.refAt v r n (k+1)) := by
        refine CellTrace.step two ?_
        rw [eT]; exact CellTrace.nil _
      have lv0 : (atHead st Yv (n+1)).Level 1 := by
        simpa using atHead_level st Yv (n+1) (t := 1) lv (by rw [KM]; omega)
      have t0 : (atHead st Yv (n+1)).τ = 1 := by
        rw [atHead_τ, KM, tp.2]; omega
      have noTop : ∀ st' : ColumnWalkCore.State P v X V H (k+1) (ColumnWalkCore.refAt v r n (k+1)),
          st'.Top → st'.K = hmax v + 1 + (n+1) → 1 ≤ st'.τ → False := by
        intro st' tp' hK' t'
        have := tau_eq st'
        rw [tp'.2, hK'] at this
        omega
      rcases (show (e2 = 1 ∧ δF = 1 ∧ δg = 1) ∨ (e2 = 0 ∧ ((δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1)))
          by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hδ⟩
      · -- e' = 1: reference then two moves
        obtain ⟨st'', re'', lv'', tm''⟩ := hd data hk kM kD
          (by rw [hF, hg]; push_cast; ring) (atHead st Yv (n+1)) 1 zero_le_one le_rfl Yv rfl lv0
        obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr1 st'' re''
        refine ⟨st', by simpa using lv' 1 lv'', Or.inl ⟨?_, by omega⟩⟩
        rcases rt with re' | ⟨tp', hK'⟩
        · exact re'
        · exact (noTop st' tp' hK' (by omega)).elim
      · -- e' = 0: reference then one move
        obtain ⟨st'', re'', lv'', tm''⟩ := hs data hk kM kD
          (by rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
          (atHead st Yv (n+1)) Yv rfl lv0
        obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr1 st'' re''
        refine ⟨st', (lv' 1 lv'').mono (by norm_num), Or.inl ⟨?_, by omega⟩⟩
        rcases rt with re' | ⟨tp', hK'⟩
        · exact re'
        · exact (noTop st' tp' hK' (by omega)).elim

/-! ## Use in integration -/

/-- **ColumnWalk with CarryTop discharged.** -/
theorem columnWalk_head (start : ColumnWalkCore.Start) (refOne : ColumnWalkCore.RefOne)
    (single : ColumnWalkCore.Single) (double : ColumnWalkCore.Double) (hs : HeadSingle)
    (hd : HeadDouble) (uclock : ColumnWalkCore.UClock) : WalkAdapter.ColumnWalk :=
  ColumnWalkCore.columnWalk_steps start refOne single double (carryTop hs hd) uclock

/-- **Walk with CarryTop discharged.** -/
theorem walk_head (start : ColumnWalkCore.Start) (refOne : ColumnWalkCore.RefOne)
    (single : ColumnWalkCore.Single) (double : ColumnWalkCore.Double) (hs : HeadSingle)
    (hd : HeadDouble) (uclock : ColumnWalkCore.UClock) : Integration.Walk :=
  ColumnWalkCore.walk_steps start refOne single double (carryTop hs hd) uclock

end

end FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.bit_inj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.cell_inj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.refAt_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.head_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.head_K
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.toRef
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.carryTop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.columnWalk_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CWCarryTop.walk_head
