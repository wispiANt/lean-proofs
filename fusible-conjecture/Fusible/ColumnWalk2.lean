-- `ColumnWalk2`: the column walk assembled from the step modules,
-- so that Walk rests only on the smallest leaves.
module

public import Fusible.CWStart
public import Fusible.CWRefOne
public import Fusible.CWSingle
public import Fusible.CWDouble
public import Fusible.CWCarryTop
public import Fusible.CWUClock

@[expose] public section

/-! Second version of `ColumnWalkCore.columnWalk_steps`, with the corrections of the step modules:
* `Single` → `CWSingle.SingleW` (τ does not decrease), proved by `CWSingle.singleW`;
* `Start` → `CWStart.StartTop` (edge/bottom may start at the head v),
  proved by `CWStart.start_top`, plus the step from the head after D (`head_step`);
* `CarryTop` from `carryTop2`: `CWCarryTop.carryTop` with its head single move narrowed to the
  argument's case ("With e=1, Y=v there are no runs. A lowering is a limit move"): a successor
  run at the head is moved by `CWSingle.SuccStage`, a limit side by the leaf `HeadLimit`;
* RefOne, UClock, Double from `CWRefOne.refOne`, `CWUClock.uclock`, `CWDouble.double_proved`.
The head at the exit column in edge/bottom is the one named hypothesis `HeadAtL`.
Nothing of ColumnWalkCore or the step modules is restated: `carry_phase2` and `carryTop2` are the
compiled proofs of `carry_phase` and `carryTop` with the corrected input types. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
open CWCarryTop (HeadDouble head_K tau_eq atHead atHead_level atHead_τ toRef T_head refAt_head
  cell_ge)
noncomputable section

/-! ## Leaves introduced here -/

/-- **Single step at the head, limit side (started at the head; after D in edge/bottom).** `CWSingle.LimitMove` with the walk
started at the head cell over v (index q) and the visit at v itself at time 0, on the head
columns `k₀ ≤ k ≤ M`: the lowered roof x has a limit stage, the other roof holds; a real
level-one visit at k+1 from the same head cell, τ larger by one. -/
def HeadLimit : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k q : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k ≤ M v n → k < l → ∀ {x y : ℚ},
  ((x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) →
  roof x (k+1) + bit (k+1) = roof x k → roof y (k+1) = roof y k →
  (∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → c.j = 0) →
  ∀ st : State P v X V H k (cellR v q), st.Y = v → st.d0 = 0 → st.Level 1 →
  ∃ st' : State P v X V H (k+1) (cellR v q), st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- **The head at the exit column in edge/bottom.**
In edge/bottom (`D ≤ h(v)+n`) the walk may still sit at the head v at column l (time −1, level
one, τ ≥ 0; then `l ≤ M`). The argument says the exit visit is real ("strictly below v, hence
real") and that edge and bottom "already reached D", where the
table gives only τ ≥ 0. Asked here: the exit count (12) of
`WalkAdapter.ColumnWalk` for this data. -/
def HeadAtL : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  D ≤ hmax v + n → l ≤ M v n →
  ∀ st : State P v X V H l r, st.Top → st.Level 1 → 0 ≤ st.τ →
  ∀ (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ},
    S3Project.Projection omegaBaseOne c.core s N → N ≤ V →
    ∃ d k δA δB : ℕ, CellTrace 2 r d (cellR ((c.core + N) / 2) k) ∧ δA + δB ≤ 1 ∧
      S3Core.clock l c.p c.i + 1 ≤ hmax ((c.core + N) / 2) + 1 + k + δA ∧
      s + (H - l) + c.j ≤ hmax ((c.core + N) / 2) + 1 + k + 1 + δB ∧
      l ≤ d + (hmax ((c.core + N) / 2) + 1 + k) + 1

/-! ## One lowering from the head cell -/

/-- One lowering from the head cell over v at time 0: a successor side moves by `SuccStage`
(τ kept), a limit side by `HeadLimit` (τ+1). With no runs (the head)
 the move is a limit move and τ grows by one. -/
theorem head_one (succ : CWSingle.SuccStage) (hl : HeadLimit)
    {P v X V r : ℚ} {n D l H k q : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kM : k ≤ M v n) (kl : k < l)
    (hlow : roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
      roof (V - bit H) k + roof (X + bit H) k)
    (st : State P v X V H k (cellR v q)) (Yv : st.Y = v) (d0 : st.d0 = 0) (lv : st.Level 1) :
    ∃ st' : State P v X V H (k+1) (cellR v q), st'.Real ∧ st'.Level 1 ∧ st.τ ≤ st'.τ ∧
      (st.cA.j = 0 → st.cB.j = 0 → st.τ + 1 ≤ st'.τ) := by
  obtain ⟨x, y, xy, hx, hy⟩ := CWSingle.one_mover hlow
  have re : st.Real := by show (0 : ℤ) ≤ st.d0; rw [d0]
  obtain ⟨A, c, hcA, uniq, hc⟩ : ∃ (A : ℚ) (c : S3Core.CeilingCore P v A k), A = roof x k ∧
      (∀ {A' : ℚ} (c' : S3Core.CeilingCore P v A' k), A' = roof x k → c'.j = c.j) ∧
      (c.j = st.cA.j ∨ c.j = st.cB.j) := by
    rcases CWSingle.sides_of st xy with ⟨hA, -⟩ | ⟨-, hB⟩
    · exact ⟨_, st.cA, hA, fun c' h => (CWSingle.cc_eq c' st.cA (h.trans hA.symm)).2.2.2.2,
        Or.inl rfl⟩
    · exact ⟨_, st.cB, hB, fun c' h => (CWSingle.cc_eq c' st.cB (h.trans hB.symm)).2.2.2.2,
        Or.inr rfl⟩
  by_cases hj : 0 < c.j
  · obtain ⟨st', re', lv', hτ⟩ := CWSingle.succ_step succ data hk kl xy hx hy c hcA hj st re lv
    refine ⟨st', re', lv', hτ.ge, fun ja jb => ?_⟩
    exfalso
    rcases hc with h | h <;> omega
  · obtain ⟨st', re', lv', hτ⟩ := hl data hk kM kl xy hx hy
      (fun c' h => by rw [uniq c' h]; omega) st Yv d0 lv
    exact ⟨st', re', lv', by omega, fun _ _ => hτ⟩

/-- **Why `CWCarryTop.HeadSingle` is replaced (Overstrong certificate).** `HeadSingle` asks τ+1
for every single move from the head, also when the lowered side is a successor run. With
`SuccStage` every real state after that move has the old τ (`CWSingle.successor_no_gain`), so
`HeadSingle` fails at any such head state. The head has no runs. -/
theorem headSingle_fails (hs : CWCarryTop.HeadSingle) (succ : CWSingle.SuccStage)
    {P v X V r : ℚ} {n D l H k q : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : hmax v + n ≤ k) (kM : k ≤ M v n) (kD : k < D) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    {A : ℚ} (c : S3Core.CeilingCore P v A k) (hcA : A = roof x k) (hcj : 0 < c.j)
    (st : State P v X V H k (cellR v q)) (Yv : st.Y = v) (d0 : st.d0 = 0) (lv : st.Level 1) :
    False := by
  have Dl := data.start
  have hlow : roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
      roof (V - bit H) k + roof (X + bit H) k := by
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have re : st.Real := by show (0 : ℤ) ≤ st.d0; rw [d0]
  have k0k : k0 v n D ≤ k := le_trans (min_le_right _ _) hk
  obtain ⟨st', re', -, gain⟩ := hs data hk kM kD hlow st Yv d0 lv
  have same := CWSingle.successor_no_gain succ data k0k (by omega) xy hx hy c hcA hcj st re lv
    st' re'
  omega

/-! ## After D: the walk from a real visit or from the head -/

/-- **The head after D.** In edge/bottom the walk may be at the head
v at a column `D ≤ k ≤ M` (time −1, level one, τ ≥ 0). Then `K = M` (`CWCarryTop.head_K`), so
`k+1 ≤ M`, and the one lowering of the column (`one_lowering`) taken from the head cell and
returned to the walk start (`toRef`) gives level one and τ ≥ 0 at k+1: a real visit (limit
move) or again the head (a successor run moved, Y unchanged). -/
theorem head_step (succ : CWSingle.SuccStage) (hl : HeadLimit)
    {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hDk : D ≤ k) (kl : k < l) (kM : k ≤ M v n) {R : ℚ} (hR : R = refAt v r n k)
    (st : State P v X V H k R) (tp : st.Top) (lv : st.Level 1) (tm : 0 ≤ st.τ) :
    k + 1 ≤ M v n ∧ ∃ st' : State P v X V H (k+1) R, st'.Level 1 ∧
      ((st'.Real ∧ 0 ≤ st'.τ) ∨ (st'.Top ∧ 0 ≤ st'.τ)) := by
  subst hR
  obtain ⟨KM, tr⟩ := head_K data kM st tp
  have τe := tau_eq st
  rw [tp.2, KM] at τe
  have hMd : M v n = hmax v + 1 + n := rfl
  have Yv : st.Y = v := tp.1
  have k0k : k0 v n D ≤ k := le_trans (min_le_left _ _) hDk
  obtain ⟨st'', re'', lv'', t1, -⟩ := head_one succ hl data k0k kM kl
    (one_lowering data hDk kl) (atHead st Yv n) Yv rfl
    (by simpa using atHead_level st Yv n (t := 0) lv (by rw [KM]; omega))
  have t0 : (atHead st Yv n).τ = st.τ + 1 := by
    rw [atHead_τ, KM, tp.2]; omega
  obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr st'' re''
  refine ⟨by omega, st', lv' 1 lv'', ?_⟩
  rcases rt with re' | ⟨tp', -⟩
  · exact Or.inl ⟨re', by omega⟩
  · exact Or.inr ⟨tp', by omega⟩

/-- **The column induction from D to l, with the head.** Real visits move by
`SingleW` (τ ≥ −1 kept); a head in edge/bottom moves by `head_step`. -/
theorem after_D (succ : CWSingle.SuccStage) (hl : HeadLimit) (single : CWSingle.SingleW)
    {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    (st0 : State P v X V H D r) (lv0 : st0.Level 1)
    (h0 : (st0.Real ∧ -1 ≤ st0.τ) ∨ (st0.Top ∧ 0 ≤ st0.τ ∧ D ≤ hmax v + n)) :
    ∀ j, D + j ≤ l → ∃ st : State P v X V H (D + j) r, st.Level 1 ∧
      ((st.Real ∧ -1 ≤ st.τ) ∨ (st.Top ∧ 0 ≤ st.τ ∧ D ≤ hmax v + n ∧ D + j ≤ M v n)) := by
  have hMd : M v n = hmax v + 1 + n := rfl
  intro j
  induction j with
  | zero =>
    intro _
    rcases h0 with h | ⟨tp, tm, hD⟩
    · exact ⟨st0, lv0, Or.inl h⟩
    · exact ⟨st0, lv0, Or.inr ⟨tp, tm, hD, by omega⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨st, lv, ⟨re, tm⟩ | ⟨tp, tm, hD, kM⟩⟩ := ih (by omega)
    · have k0le : k0 v n D ≤ D + j := le_trans (min_le_left _ _) (Nat.le_add_right _ _)
      obtain ⟨st', re', lv', tm'⟩ := single data k0le (by omega)
        (one_lowering data (Nat.le_add_right _ _) (by omega))
        (refAt_eq data (by omega : D ≤ D + j + 1)).symm st re lv
      exact ⟨st', lv', Or.inl ⟨re', by omega⟩⟩
    · obtain ⟨k1, st', lv', rest⟩ := head_step succ hl data (Nat.le_add_right D j) (by omega) kM
        (refAt_eq data (Nat.le_add_right D j)).symm st tp lv tm
      rcases rest with ⟨re', tm'⟩ | ⟨tp', tm'⟩
      · exact ⟨st', lv', Or.inl ⟨re', by omega⟩⟩
      · exact ⟨st', lv', Or.inr ⟨tp', tm', hD, k1⟩⟩

/-! ## The carry phase with the corrected inputs -/

/-- `ColumnWalkCore.carry_phase` with `StartTop` (its carry branch is `Start`'s) and `SingleW`;
the proof is the compiled one (`CWSingle` checked that it needs only τ ≤ τ′). -/
theorem carry_phase2 (start : CWStart.StartTop) (refOne : RefOne) (single : CWSingle.SingleW)
    (double : Double) (top : CarryTop) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (hc : hmax v + n < D) :
    ∀ j, hmax v + n + j ≤ D →
      ∃ (st : State P v X V H (hmax v + n + j) (refAt v r n (hmax v + n + j))) (e : ℤ),
        (e : ℚ) = carry v X V r n H (hmax v + n + j) ∧ CarryInv st n e := by
  have Dl := data.start
  have k0eq : k0 v n D = hmax v + n := by unfold k0; omega
  intro j
  induction j with
  | zero => intro _; simpa using (start data).2 hc
  | succ j ih =>
    intro hj
    obtain ⟨st, e, he, inv⟩ := ih (by omega)
    rw [show hmax v + n + (j+1) = hmax v + n + j + 1 by omega]
    generalize hk : hmax v + n + j = k at st he inv hj ⊢
    have kD : k < D := by omega
    have k0k : k0 v n D ≤ k := by omega
    obtain ⟨e', e'1, he'⟩ := carry_val data (k := k+1) (by omega) (by omega)
    obtain ⟨e0, e01, he0⟩ := carry_val data k0k (by omega)
    have ee : e = e0 := by exact_mod_cast he.trans he0
    subst ee
    obtain ⟨δF, δF1, hF⟩ := roof_drop (V - bit H) k
    obtain ⟨δg, δg1, hg⟩ := roof_drop (X + bit H) k
    obtain ⟨z, z1, hz, zM⟩ := ref_drop data k
    have id := carry_step he0 he' hF hg hz
    obtain ⟨lv, rest⟩ := inv
    rcases rest with ⟨re, tm⟩ | ⟨re, hM, e0z, tm⟩ | ⟨tp, kM, tm⟩
    · -- a real visit with τ ≥ e (rows)
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
      · -- reference bit zero
        have hR : refAt v r n k = refAt v r n (k+1) := by rw [hz]; simp
        rw [← hR]
        rcases (show e0 = 0 ∨ e0 = 1 by omega) with rfl | rfl
        · -- e = 0, z = 0: two lowerings ("Two moves")
          have d1 : δF = 1 := by omega
          have d2 : δg = 1 := by omega
          have e'0 : e' = 0 := by omega
          subst d1 d2 e'0
          obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
            (by rw [hF, hg]; push_cast; ring) hR st 0 le_rfl zero_le_one re (by simpa using lv)
          exact ⟨st', 0, by rw [he']; simp, lv', Or.inl ⟨re', by omega⟩⟩
        · rcases (show e' = 0 ∨ e' = 1 by omega) with rfl | rfl
          · -- e = 1, z = 0, e' = 0: no lowering ("Spend one")
            have d1 : δF = 0 := by omega
            have d2 : δg = 0 := by omega
            subst d1 d2
            have hF' : roof (V - bit H) (k+1) = roof (V - bit H) k := by simpa using hF
            have hg' : roof (X + bit H) (k+1) = roof (X + bit H) k := by simpa using hg
            refine ⟨st.spend hF' hg', 0, by rw [he']; simp, ?_, Or.inl ⟨re, ?_⟩⟩
            · simpa using spend_level st hF' hg' lv
            · rw [spend_τ]; omega
          · -- e = 1, z = 0, e' = 1: one lowering ("One move")
            obtain ⟨st', re', lv', tm'⟩ := single data k0k (by omega)
              (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
              hR st re (by simpa using lv)
            exact ⟨st', 1, by rw [he']; simp, by simpa using lv', Or.inl ⟨re', by omega⟩⟩
      · -- reference bit one: process it first
        have Mk : M v n ≤ k := by by_contra h; have := zM (by omega); omega
        obtain ⟨st1, re1, lv1, tm1⟩ := refOne data Mk kD (by rw [hz]; simp) st (e0 : ℤ)
          (by positivity) re lv tm
        rcases (show e0 = 0 ∨ e0 = 1 by omega) with rfl | rfl
        · rcases (show e' = 0 ∨ e' = 1 by omega) with rfl | rfl
          · -- e = 0, z = 1, e' = 0: reference then one move
            obtain ⟨st', re', lv', tm'⟩ := single data k0k (by omega)
              (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
              rfl st1 re1 (by simpa using lv1)
            exact ⟨st', 0, by rw [he']; simp, lv'.mono (by norm_num), Or.inl ⟨re', by omega⟩⟩
          · -- e = 0, z = 1, e' = 1: reference then two moves
            have d1 : δF = 1 := by omega
            have d2 : δg = 1 := by omega
            subst d1 d2
            obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
              (by rw [hF, hg]; push_cast; ring) rfl st1 1 zero_le_one le_rfl re1
              (by simpa using lv1)
            exact ⟨st', 1, by rw [he']; simp, by simpa using lv', Or.inl ⟨re', by omega⟩⟩
        · -- e = 1, z = 1: no lowering, e' = 1 ("Reference pays increment")
          have d1 : δF = 0 := by omega
          have d2 : δg = 0 := by omega
          have e'1 : e' = 1 := by omega
          subst d1 d2 e'1
          have hF' : roof (V - bit H) (k+1) = roof (V - bit H) k := by simpa using hF
          have hg' : roof (X + bit H) (k+1) = roof (X + bit H) k := by simpa using hg
          refine ⟨st1.spend hF' hg', 1, by rw [he']; simp, ?_, Or.inl ⟨re1, ?_⟩⟩
          · have := spend_level st1 hF' hg' lv1; norm_num at this; exact this
          · rw [spend_τ]; omega
    · -- carry start at M−1 with e = 0 and τ ≥ −1: z = 0, two lowerings
      have z0 : z = 0 := zM (by omega)
      subst z0
      have e00 : e0 = 0 := by exact_mod_cast e0z
      subst e00
      have d1 : δF = 1 := by omega
      have d2 : δg = 1 := by omega
      have e'0 : e' = 0 := by omega
      subst d1 d2 e'0
      have hR : refAt v r n k = refAt v r n (k+1) := by rw [hz]; simp
      rw [← hR]
      obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
        (by rw [hF, hg]; push_cast; ring) hR st 0 le_rfl zero_le_one re (by simpa using lv)
      exact ⟨st', 0, by rw [he']; simp, lv', Or.inl ⟨re', by omega⟩⟩
    · -- the head v
      obtain ⟨st', inv'⟩ := top data (by omega) kD kM st (e0 : ℤ) (e' : ℤ)
        (by rw [he0]; simp) (by rw [he']; simp) tp lv tm
      exact ⟨st', (e' : ℤ), by rw [he']; simp, inv'⟩

/-! ## The head in carry -/

/-- `CWCarryTop.carryTop` with its two head single moves made by `head_one` (at both, the τ count
of `head_K` gives `j_A = j_B = 0`, so the move is a limit move and τ grows by one). -/
theorem carryTop2 (succ : CWSingle.SuccStage) (hl : HeadLimit) (hd : HeadDouble) :
    ColumnWalkCore.CarryTop := by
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
      have j0 : st.cA.j = 0 ∧ st.cB.j = 0 := by omega
      obtain ⟨st'', re'', lv'', -, tmj⟩ := head_one succ hl data k0k kM (by omega)
        (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
        (atHead st Yv n) Yv rfl
        (by simpa using atHead_level st Yv n (t := 0) lv (by rw [KM]; omega))
      have tm'' := tmj j0.1 j0.2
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
        obtain ⟨st'', re'', lv'', -, tmj⟩ := head_one succ hl data k0k kM (by omega)
          (by rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
          (atHead st Yv (n+1)) Yv rfl lv0
        have tm'' := tmj jA0 jB0
        obtain ⟨st', lv', tm', rt⟩ := toRef data.fv tr1 st'' re''
        refine ⟨st', (lv' 1 lv'').mono (by norm_num), Or.inl ⟨?_, by omega⟩⟩
        rcases rt with re' | ⟨tp', hK'⟩
        · exact re'
        · exact (noTop st' tp' hK' (by omega)).elim

/-! ## Main theorems -/

/-- **ColumnWalk from the corrected step types.** Carry: `carry_phase2` to D
(real, level one, τ ≥ 1). Edge/bottom: `StartTop` at D, real or the head.
Then `after_D` to l, and the exit count (`exit_count`), or `HeadAtL` if the
walk is still at the head at l. -/
theorem columnWalk2 (start : CWStart.StartTop) (refOne : RefOne) (single : CWSingle.SingleW)
    (double : Double) (top : CarryTop) (succ : CWSingle.SuccStage) (hl : HeadLimit)
    (atL : HeadAtL) (uclock : UClock) : WalkAdapter.ColumnWalk := by
  intro P v X V r n D l H data c s N pr NV
  have Dl := data.start
  obtain ⟨st0, lv0, h0⟩ : ∃ st0 : State P v X V H D r, st0.Level 1 ∧
      ((st0.Real ∧ -1 ≤ st0.τ) ∨ (st0.Top ∧ 0 ≤ st0.τ ∧ D ≤ hmax v + n)) := by
    by_cases hc : hmax v + n < D
    · have w := data.widthOK
      unfold Integration.LocalWidth at w
      obtain ⟨-, -, -, cases⟩ := w
      have DM : M v n < D := by
        unfold M; rcases cases with ⟨_, lt, _⟩ | ⟨_, _, hD⟩ | ⟨_, _, hD⟩ <;> omega
      have key := carry_phase2 start refOne single double top data hc (D - (hmax v + n))
        (by omega)
      rw [show hmax v + n + (D - (hmax v + n)) = D by omega, refAt_eq data le_rfl] at key
      obtain ⟨st, e, he, lv, rest⟩ := key
      have e1 : e = 1 := by rw [carry_at_D data] at he; exact_mod_cast he
      subst e1
      rcases rest with ⟨re, tm⟩ | ⟨-, hM, -⟩ | ⟨-, kM, -⟩
      · exact ⟨st, lv, Or.inl ⟨re, by omega⟩⟩
      · omega
      · omega
    · obtain ⟨st, lv, tm, rt⟩ := (start data).1 (by omega)
      rcases rt with re | tp
      · exact ⟨st, lv, Or.inl ⟨re, by omega⟩⟩
      · exact ⟨st, lv, Or.inr ⟨tp, tm, by omega⟩⟩
  have key := after_D succ hl single data st0 lv0 h0 (l - D) (by omega)
  rw [Nat.add_sub_cancel' Dl] at key
  obtain ⟨st, lv, ⟨re, tm⟩ | ⟨tp, tm, hD, lM⟩⟩ := key
  · exact exit_count uclock data c pr st re lv tm
  · exact atL data hD lM st tp lv tm c pr NV

/-- **ColumnWalk on the leaves.** PROVED UNDER `InitialWalk`,
`SuccStage` and `LimitMove`, `OneMove` and `JointMove`, `HeadLimit` and
`HeadDouble` (the moves started at the head cell over v) and `HeadAtL` (the head at the exit
column in edge/bottom). RefOne and UClock are proved (`CWRefOne`, `CWUClock`). -/
theorem columnWalk_leaves (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : HeadLimit) (hd : HeadDouble) (atL : HeadAtL) : WalkAdapter.ColumnWalk :=
  columnWalk2 (CWStart.start_top iw) CWRefOne.refOne (CWSingle.singleW succ lim)
    (CWDouble.double_proved one joint) (carryTop2 succ hl hd) succ hl atL CWUClock.uclock

/-- **Walk on the same leaves**, through `WalkAdapter.walk_proved`. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : HeadLimit) (hd : HeadDouble) (atL : HeadAtL) : Integration.Walk :=
  WalkAdapter.walk_proved (columnWalk_leaves iw succ lim one joint hl hd atL)

end

end FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.head_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.headSingle_fails
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.head_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.after_D
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.carry_phase2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.carryTop2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.columnWalk2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.columnWalk_leaves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalk2.walk_leaves
