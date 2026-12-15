-- `LeafStageKeep`: the leaf StageKeep of `Shifts`, proved
-- exactly as stated there.
module

public import Fusible.Shifts
public import Fusible.S3Transport

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagekeep
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_succ)
noncomputable section

/-- IH is inherited by every smaller bound. -/
theorem ih_mono {P Q : ℚ} (ih : IH P) (le : Q ≤ P) : IH Q :=
  fun t ft lt => ih t ft (lt.trans_le le)

theorem two_bit (k : ℕ) : 2 * bit (k+1) = bit k := by
  rw [bit_succ]; ring

/-- A least grid is determined by one grid and one missing coarser grid. -/
theorem least_eq {x : ℚ} {k g : ℕ} (least : LeastGrid x k) (gx : EnxLimit.Grid x (g+1))
    (ng : ¬ EnxLimit.Grid x g) : k = g+1 := by
  rcases lt_trichotomy k (g+1) with lt | eq | gt
  · exact (ng (gUp least.1 (by omega))).elim
  · exact eq
  · exact (least.2 _ gt gx).elim

/-- `y + b_m` with y on a coarser grid has least grid exactly m (m > 0). -/
theorem least_add_bit {y : ℚ} {m : ℕ} (gy : EnxLimit.Grid y m) :
    LeastGrid (y + bit (m+1)) (m+1) := by
  refine ⟨gAdd (gUp gy (by omega)) (gPow _ _ le_rfl), fun i lt gi => ?_⟩
  have g' : EnxLimit.Grid (y + bit (m+1)) m := gUp gi (by omega)
  have : EnxLimit.Grid (bit (m+1)) m := by
    have := gSub g' gy
    rwa [add_sub_cancel_left] at this
  exact Shifts.not_grid_bit m this

theorem ref_shift (x d v : ℚ) (n : ℕ) : ref (x + d) v n = ref x v n + 2 * d := by
  unfold ref partner; ring

/-- **One half tick.** Under IH below P, an Ω point of stage at least A on least
grid j keeps stage at least A after adding `b_{j+1}`, if the result is below P. Induction on j:
at an interior point the strict chart halves the depth and doubles the displacement;
at a positive edge the result is the next edge; at a translate `v+1` the stage of
`Sv+1` rounds up to the half tick. -/
theorem half_tick (A : OmegaBase) : ∀ (j : ℕ) {P x : ℚ}, IH P →
    OrderedOmegaDerivative A x → LeastGrid x j → x + bit (j+1) < P →
    OrderedOmegaDerivative A (x + bit (j+1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j rec =>
  intro P x ih r least top
  have bp := bit_pos (j+1)
  have xP : x < P := by linarith
  have x2 : 2 ≤ x := by
    have := orderedOmegaDerivative_first A (ih_mono ih xP.le) r
    linarith [A.2.2]
  by_cases bot : Theorem6.Bottom x
  · obtain ⟨v, n, fv, rfl⟩ := bot
    have Av : A.val ≤ v :=
      (orderedOmegaDerivative_bottom_iff A n fv (ih_mono ih xP.le)).mp r
    have hv := Splits.gridF fv (le_refl (hmax v))
    cases n with
    | zero =>
      -- translate v+1: round the stage of Sv+1 up to the half tick
      rw [Theorem6.edge_zero] at least top ⊢
      have gx : EnxLimit.Grid (v+1) (hmax v) := gAdd hv (gOne _)
      have jh : j ≤ hmax v := by
        by_contra! h
        exact least.2 _ h gx
      have fs : IsFusible (Theorem6.S v) := (succ_eq fv).1
      have sv : A.val ≤ Theorem6.S v := Av.trans (le_add_of_nonneg_right (gapOf_pos v).le)
      have rs := orderedOmegaDerivative_translate A fs sv
      have gap : gapOf v ≤ bit (j+1) := by
        change bit (hmax v + 1) ≤ bit (j+1)
        exact bit_le (by omega)
      have groof : EnxLimit.Grid (v+1+bit (j+1)) (j+1) :=
        gAdd (gUp least.1 (by omega)) (gPow _ _ le_rfl)
      exact S3Transport.stage_round_up_to_grid_roof ih A groof top.le
        (by change v+1+bit (j+1)-bit (j+1) < v + gapOf v + 1; linarith [gapOf_pos v])
        (by change v + gapOf v + 1 ≤ v+1+bit (j+1); linarith) rs
    | succ m =>
      -- positive edge: the half tick is the next edge
      have ev : ∀ i, Theorem6.edge v i = v + 1 + bit (hmax v + 1) - bit (hmax v + 1 + i) := by
        intro i
        unfold Theorem6.edge Theorem6.S gapOf bit
        rw [pow_add]; field_simp; ring
      have gc : EnxLimit.Grid (v + 1 + bit (hmax v + 1)) (hmax v + 1 + m) :=
        gAdd (gAdd (gUp hv (by omega)) (gOne _)) (gPow _ _ (by omega))
      have gm : EnxLimit.Grid (Theorem6.edge v (m+1)) (hmax v + 1 + m + 1) := by
        rw [ev]; exact gSub (gUp gc (by omega)) (gPow _ _ le_rfl)
      have ngm : ¬ EnxLimit.Grid (Theorem6.edge v (m+1)) (hmax v + 1 + m) := by
        intro g
        rw [ev] at g
        have := gSub gc g
        rw [show v + 1 + bit (hmax v + 1) - (v + 1 + bit (hmax v + 1) - bit (hmax v + 1 + (m+1)))
          = bit (hmax v + 1 + m + 1) by ring] at this
        exact Shifts.not_grid_bit _ this
      have jk := least_eq least gm ngm
      subst jk
      have e2 : Theorem6.edge v (m+1) + bit (hmax v + 1 + m + 1 + 1) = Theorem6.edge v (m+2) := by
        rw [ev, ev]; ring_nf
      rw [e2]
      exact orderedOmegaDerivative_bottom A (m+2) fv Av
  · -- interior: one strict chart step
    obtain ⟨fv, v1, lo, hi⟩ := strict_canonical_edges x2 bot
    obtain ⟨bound, _, _, _⟩ := StrictProof.stripTick x2
      (fun b => bot (StrictCharts.bottom_iff.mp b)) least.1
    obtain ⟨jp, lt⟩ := interior_grid_step x2 (fun b => bot (StrictCharts.bottom_iff.mp b)) least
    set v := base x
    set n := idx x
    have hv := Splits.gridF fv (le_refl (hmax v))
    have ge : EnxLimit.Grid (Theorem6.edge v (n+1)) (hmax v + 1 + n + 1) := by
      have e : Theorem6.edge v (n+1) = v + 1 + bit (hmax v + 1) - bit (hmax v + 1 + (n+1)) := by
        unfold Theorem6.edge Theorem6.S gapOf bit
        rw [pow_add]; field_simp; ring
      rw [e]
      exact gSub (gAdd (gAdd (gUp hv (by omega)) (gOne _)) (gPow _ _ (by omega)))
        (gPow _ _ (by omega))
    have step := gStep least.1 (gUp ge (by omega)) hi
    have xh : x + bit (j+1) < Theorem6.edge v (n+1) := by
      have := bit_succ j
      change x + bit j ≤ _ at step
      linarith [bit_pos j]
    have lo' : Theorem6.edge v n < x + bit (j+1) := by linarith
    have wx := orderedOmegaDerivative_window_iff A ih fv lo hi xP.le
    have wx' := orderedOmegaDerivative_window_iff A ih fv lo' xh top.le
    have rx : OrderedOmegaDerivative A (ref x v n) := wx.mp r
    have desc : ref (x + bit (j+1)) v n < x + bit (j+1) :=
      (Theorem6.Interior.step fv (by linarith) lo' xh).descends
    have shift : ref (x + bit (j+1)) v n = ref x v n + bit (j-1+1) := by
      rw [ref_shift, two_bit, show j-1+1 = j by omega]
    have lt' : LeastGrid (ref x v n) (j-1) := lt
    have := rec (j-1) (by omega) ih rx lt' (by rw [← shift]; linarith)
    exact wx'.mpr (shift ▸ this)

/-- **StageKeep, exact slot of `Shifts`.** Iterate the half tick from
depth j to depth a: `x + b_j − b_a = x + b_{j+1} + … + b_a`. -/
theorem stageKeep_proved : Shifts.StageKeep := by
  intro P x j a A ih r least ja top
  obtain ⟨i, rfl⟩ : ∃ i, a = j + i := ⟨a - j, by omega⟩
  suffices key : ∀ i' ≤ i, OrderedOmegaDerivative A (x + bit j - bit (j+i')) from key i le_rfl
  intro i'
  induction i' with
  | zero => intro _; simpa using r
  | succ i' rec =>
    intro le
    have ri := rec (by omega)
    have mono : x + bit j - bit (j+(i'+1)) ≤ x + bit j - bit (j+i) := by
      linarith [bit_le (show j+(i'+1) ≤ j+i by omega)]
    have eq : x + bit j - bit (j+i') + bit (j+i'+1) = x + bit j - bit (j+(i'+1)) := by
      have := bit_succ (j+i')
      rw [show j+(i'+1) = j+i'+1 by omega]; linarith
    have lg : LeastGrid (x + bit j - bit (j+i')) (j+i') := by
      cases i' with
      | zero => simpa using least
      | succ i'' =>
        have gy : EnxLimit.Grid (x + bit j - bit (j+i'')) (j+i'') :=
          gSub (gAdd (gUp least.1 (by omega)) (gPow _ _ (by omega))) (gPow _ _ (by omega))
        have h := least_add_bit gy
        have e : x + bit j - bit (j+i'') + bit (j+i''+1) = x + bit j - bit (j+(i''+1)) := by
          have := bit_succ (j+i'')
          rw [show j+(i''+1) = j+i''+1 by omega]; linarith
        rwa [e, show j+i''+1 = j+(i''+1) by omega] at h
    have := half_tick A (j+i') ih ri lg (by rw [eq]; linarith)
    rwa [eq] at this

/-- Wiring check: the leaf plugs into its consumer in `Shifts` unchanged. -/
theorem equalLiftN_of_prevTick (prev : Shifts.PrevTick) : Shifts.EqualLiftN :=
  Shifts.equalLiftN_proved stageKeep_proved prev

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagekeep

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagekeep.half_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagekeep.stageKeep_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagekeep.equalLiftN_of_prevTick
