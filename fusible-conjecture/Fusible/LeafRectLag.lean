-- `LeafRectLag`: `Leaf_jointthreeshifts.RectLag`, the lag on the rectangle
module

public import Fusible.LeafJointThreeShifts

@[expose] public section

/-! **The lag is kept on the rectangle (case 3 of the joint trace, kept order).** The argument: "the final witness above a stays above a for all intermediate smaller stages, and
monotonicity keeps their lag at a constant. Changing the larger argument below that witness keeps
the lag." Write `a, b` for the old cores (equal to their stages, since `j_A = j_B = 0`),
`a' < a`, `b' < b` for the new ones, `s = s(b,a)` and `s' = s(b',a')`.

1. **Changing the larger argument below the witness** (`lag_window`). If `a' ≤ a` and `a` lies
   below the first stage-b' point `N(b',a')` above `a'`, then `s(b',a') = s(b',a)`. Proof by
   well-founded descent along T, as in `S3Project.projection`: on the strip window of `a'`, T is
   affine of slope 2 (`T_eq`), the witness lies in the same window, and a stage point in
   `(T a', T a]` would pull back (`orderedOmegaDerivative_window_iff`) to a stage point in
   `(a', a]`. So the first witness above `T a'` lies above `T a` and the lags step down together.
   Case 3 is `¬Larger`, i.e. `a < N(b',a')`.
2. **The smaller stage at a** (`rectLag`). `b' < b` gives `s(b',a) ≥ s` (every iterate before s
   is at least `b+1 > b'+1`). The projection `(b',a)` exists (witness `N(b',a')`), and case 3 is
   `¬Smaller`, i.e. `s(b',a) ≤ s`.

So `s' = s(b',a) = s`. No named input is left. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rectlag
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State baseOf)
open Leaf_jointtrace (Kept Setup Smaller Larger ThreeShifts)
open S3Project (Lag First Projection)
noncomputable section

/-! ## The threshold lag (10) along T -/

/-- Below `b+1` the lag is zero and only zero. -/
theorem lag_zero_iff {b : OmegaBase} {x : ℚ} (h : x < b.val + 1) (s : ℕ) : Lag b x s ↔ s = 0 := by
  constructor
  · intro l
    by_contra hs
    have := l.2 0 (Nat.pos_of_ne_zero hs)
    simp only [Function.iterate_zero, id_eq] at this
    linarith
  · rintro rfl
    exact ⟨by simp only [Function.iterate_zero, id_eq]; exact h,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- At or above `b+1` the lag is one more than the lag of `T x`. -/
theorem lag_succ_iff {b : OmegaBase} {x : ℚ} (h : b.val + 1 ≤ x) (s : ℕ) :
    Lag b x (s+1) ↔ Lag b (T x) s := by
  unfold Lag
  rw [Function.iterate_succ_apply]
  constructor
  · rintro ⟨l, f⟩
    refine ⟨l, fun i hi => ?_⟩
    have := f (i+1) (by omega)
    rwa [Function.iterate_succ_apply] at this
  · rintro ⟨l, f⟩
    refine ⟨l, fun i hi => ?_⟩
    cases i with
    | zero => simp only [Function.iterate_zero, id_eq]; exact h
    | succ j => rw [Function.iterate_succ_apply]; exact f j (by omega)

/-- At or above `b+1` the lag is not zero. -/
theorem lag_ne_zero {b : OmegaBase} {x : ℚ} (h : b.val + 1 ≤ x) : ¬ Lag b x 0 := by
  intro l
  have := l.1
  simp only [Function.iterate_zero, id_eq] at this
  linarith

/-! ## One strip window (as in `S3Project.projection`) -/

theorem ref_affine (v x y : ℚ) (n : ℕ) : ref y v n = ref x v n + 2 * (y - x) := by
  unfold ref partner; ring

theorem z_eq (v : ℚ) : Theorem6.Z v = v + 2 * bit (hmax v + 1) := by
  unfold Theorem6.Z gapOf bit; ring

/-- The upper edge of a window maps to the translate `v+1`. -/
theorem ref_upper (v : ℚ) (n : ℕ) : ref (Theorem6.edge v (n+1)) v n = v + 1 := by
  have r : ref (Theorem6.edge v (n+1)) v n =
      2 * Theorem6.edge v (n+1) - 1 - (Theorem6.Z v - bit (hmax v + 1 + n)) :=
    Theorem6.partner_eq v _ n
  rw [r, Theorem6.edge_eq, show hmax v + 1 + (n+1) = (hmax v + 1 + n) + 1 by omega,
    Theorem6.bit_succ, z_eq]
  ring

/-- **Changing the larger argument below the witness keeps the lag.** Under
`IH P`: if `c ≤ a < N` where N is the first stage-b point above the occupied `c`, and `N ≤ P`,
then `c` and `a` have the same threshold lag (10) against b. -/
theorem lag_window {P : ℚ} (ih : IH P) (b : OmegaBase) :
    ∀ c : {x : ℚ // IsFusible x}, ∀ {a N : ℚ}, c.val ≤ a → First b c.val N → a < N → N ≤ P →
      ∀ s, Lag b c.val s ↔ Lag b a s := by
  intro c
  induction c using wellFounded_lt.induction with
  | h c rec =>
  intro a N ca first aN NP s
  have fa := c.property
  by_cases low : c.val < b.val + 1
  · have Neq := S3Project.first_low ih first NP low
    have ha : a < b.val + 1 := by linarith
    rw [lag_zero_iff low, lag_zero_iff ha]
  · push_neg at low
    have a1 : 1 ≤ c.val := by linarith [b.2.2]
    have iv := strip_spec a1
    set v := base c.val with hv
    set n := idx c.val with hn
    have fv : IsFusible v := iv.1
    have lo : Theorem6.edge v n ≤ c.val := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : c.val < Theorem6.edge v (n+1) := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
    have bv : b.val ≤ v := (base_spec a1).2.2 _ b.2.1 (by linarith)
    have cP : c.val < P := by linarith [first.1]
    have good := ih c.val fa cP v _ n iv
    have Tdef : T c.val = ref c.val v n := rfl
    have fTc : IsFusible (T c.val) := good.1
    have aff : ∀ y, ref y v n = T c.val + 2 * (y - c.val) := fun y => by
      rw [Tdef]; exact ref_affine v c.val y n
    -- the witness, hence a, lies in the window of c
    have wE := orderedOmegaDerivative_bottom b (n+1) fv bv
    have NE : N ≤ Theorem6.edge v (n+1) := first.2.2 _ hi wE
    have aE : a < Theorem6.edge v (n+1) := aN.trans_le NE
    have Ta : T a = ref a v n := T_eq (Theorem6.iv_of_edges fv (lo.trans ca) aE)
    have TaE : T a = T c.val + 2 * (a - c.val) := Ta.trans (aff a)
    have Tc_lt : T c.val < v + 1 := by
      have := aff (Theorem6.edge v (n+1)); rw [ref_upper] at this; linarith
    have v1c : v + 1 ≤ c.val := by
      have := (Theorem6.edge_strict v).monotone (Nat.zero_le n)
      rw [Theorem6.edge_zero] at this
      linarith
    have wv1 := orderedOmegaDerivative_translate b fv bv
    obtain ⟨N', first', N'v⟩ := S3Project.first_exists b Tc_lt wv1
    -- no stage-b point in (T c, T a]: it would pull back to one in (c, a]
    have TaN' : T a < N' := by
      by_contra hle
      push_neg at hle
      set x := c.val + (N' - T c.val) / 2 with hx
      have rx : ref x v n = N' := by rw [aff x, hx]; ring
      have cx : c.val < x := by rw [hx]; linarith [first'.1]
      have xa : x ≤ a := by rw [hx]; linarith
      have wx : OrderedOmegaDerivative b x :=
        (orderedOmegaDerivative_window_iff b ih fv (lo.trans_lt cx) (xa.trans_lt aE)
          (by linarith)).mpr (by rw [rx]; exact first'.2.1)
      have := first.2.2 x cx wx
      linarith
    have rec' := rec ⟨T c.val, fTc⟩ (by change T c.val < c.val; exact T_lt a1)
      (a := T a) (N := N') (by change T c.val ≤ T a; linarith) first' TaN' (by linarith)
    cases s with
    | zero =>
      exact ⟨fun l => absurd l (lag_ne_zero low), fun l => absurd l (lag_ne_zero (low.trans ca))⟩
    | succ s =>
      rw [lag_succ_iff low, lag_succ_iff (low.trans ca)]
      exact rec' s

/-! ## The lag on the rectangle -/

/-- With `j = 0` a ceiling core equals its stage. -/
theorem stage_eq_core {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) (hj : c.j = 0) :
    c.stage = c.core := by
  have e := Splits.sj_eq c.core c.j
  rw [c.run, hj, pow_zero, div_one] at e
  linarith

/-- The first witness of a frame is at most P (as `Leaf_jointthreeshifts.N_le` for a state). -/
theorem frame_N_le {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : CWStart.Frame P v X V H k) : fr.N ≤ P := by
  obtain ⟨⟨lt, -⟩, -, -, bx, hN, -⟩ := fr.proj
  have p1 : (1:ℚ) ≤ 2 ^ fr.s := one_le_pow₀ (by norm_num)
  have nn : (0:ℚ) ≤ (baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core := by linarith
  have q : ((baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core) / 2 ^ fr.s ≤
      (baseOf fr.cB).val + 1 - T^[fr.s] fr.cA.core := div_le_self nn p1
  have := Leaf_jointthreeshifts.core_le_stage fr.cA
  have := fr.cA.stage_le
  have := data.cut
  linarith

/-- **`Leaf_jointthreeshifts.RectLag`, PROVED.** In case 3 with the
order kept, the new lag `s(b',a')` equals the old lag `s = s(b,a)`. `¬Larger` puts a below the
new first witness `N(b',a')`, so `s(b',a') = s(b',a)` (`lag_window`). `b' < b` gives
`s(b',a) ≥ s`, and `¬Smaller` (on the projection `(b',a)` with witness `N(b',a')`) gives
`s(b',a) ≤ s`. -/
theorem rectLag : Leaf_jointthreeshifts.RectLag := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2 kp
  have ih := data.ih
  have ea := stage_eq_core st.cA S.ja
  have eb := stage_eq_core st.cB S.jb
  obtain ⟨-, sA, -, -⟩ := kp.1
  obtain ⟨-, sB, -, -⟩ := kp.2
  have pa := bit_pos (S3Core.clock k st.cA.p st.cA.i)
  have pb := bit_pos (S3Core.clock k st.cB.p st.cB.i)
  have ca := Leaf_jointthreeshifts.core_le_stage fr.cA
  have cb := Leaf_jointthreeshifts.core_le_stage fr.cB
  have o := st.order
  have a'a : fr.cA.core ≤ st.cA.core := by linarith
  have b'b : fr.cB.core < st.cB.core := by linarith
  have b'a : fr.cB.core ≤ st.cA.core := by linarith
  -- ¬Larger: a lies below the new first witness N(b',a')
  have aN : st.cA.core < fr.N := by
    by_contra h
    push_neg at h
    exact n2 ⟨kp, h⟩
  have NP := frame_N_le data fr
  obtain ⟨lag', first', -⟩ := fr.proj
  -- changing the larger argument below that witness keeps the lag
  have w := lag_window ih (baseOf fr.cB) ⟨fr.cA.core, fr.cA.limit.1⟩ a'a first' aN NP
  have lagA : Lag (baseOf fr.cB) st.cA.core fr.s := (w fr.s).mp lag'
  -- s(b',a) ≥ s since b' < b
  have ge : st.s ≤ fr.s := by
    by_contra h
    push_neg at h
    have h1 : st.cB.core + 1 ≤ T^[fr.s] st.cA.core := st.proj.1.2 fr.s h
    have h2 : T^[fr.s] st.cA.core < fr.cB.core + 1 := lagA.1
    linarith
  -- s(b',a) ≤ s by ¬Smaller
  obtain ⟨s₁, N₁, pr, -⟩ := S3Project.projection ih (baseOf fr.cB) st.cA.limit.1
    (show fr.cB.core ≤ st.cA.core from b'a) aN NP first'.2.1
  have e1 := S3Project.Lag.unique pr.1 lagA
  have le : fr.s ≤ st.s := by
    by_contra h
    push_neg at h
    exact n1 (Or.inl ⟨kp, s₁, N₁, pr, by omega⟩)
  omega

/-! ## Consumers with `RectLag` discharged -/

/-- **`Leaf_jointtrace.ThreeShifts`** under `RunRemoval` alone. -/
theorem threeShifts (rr : Leaf_jointthreeshifts.RunRemoval) : ThreeShifts :=
  Leaf_jointthreeshifts.threeShifts rectLag rr

/-- Given `ShortRun`, `ThreeShifts` is equivalent to `RunRemoval`. -/
theorem threeShifts_iff (sr : Leaf_jointtrace.ShortRun) :
    ThreeShifts ↔ Leaf_jointthreeshifts.RunRemoval :=
  Leaf_jointthreeshifts.threeShifts_iff rectLag sr

/-- **`Leaf_jointlanding.JointTrace`** without `RectLag`. -/
theorem jointTrace (h1 : Leaf_jointtrace.SmallerFirst) (amp : Leaf_jointtrace.PairAmp)
    (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun) (sr : Leaf_jointtrace.ShortRun)
    (rr : Leaf_jointthreeshifts.RunRemoval) : Leaf_jointlanding.JointTrace :=
  Leaf_jointthreeshifts.jointTrace h1 amp wit nr sr rectLag rr

/-- **`CWDouble.JointMove`** without `RectLag`. -/
theorem jointMove (h1 : Leaf_jointtrace.SmallerFirst) (amp : Leaf_jointtrace.PairAmp)
    (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun) (sr : Leaf_jointtrace.ShortRun)
    (rr : Leaf_jointthreeshifts.RunRemoval) : CWDouble.JointMove :=
  Leaf_jointthreeshifts.jointMove h1 amp wit nr sr rectLag rr

#print axioms lag_zero_iff
#print axioms lag_succ_iff
#print axioms lag_ne_zero
#print axioms ref_affine
#print axioms z_eq
#print axioms ref_upper
#print axioms lag_window
#print axioms stage_eq_core
#print axioms frame_N_le
#print axioms rectLag
#print axioms threeShifts
#print axioms threeShifts_iff
#print axioms jointTrace
#print axioms jointMove

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rectlag
