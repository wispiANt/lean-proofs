module

public import FixedProof.Corner.CubeScalar
public import FixedProof.Critical.Induct

@[expose] public section

open Finset MEF Critical
namespace Corner.Cube
noncomputable section
variable {q : ℝ} {n r t : ℕ}

/-- The scalar step for widths below `m`. -/
def Step (r t m : ℕ) (q : ℝ) : Prop :=
  ∀ (M : ℕ) (d : ℝ) (z w : Fin r → ℝ), t ≤ M → M < m → 0 ≤ d → d < 1 → (∀ i, 0 ≤ z i) → ∑ i, z i ≤ M-t+d →
    (∀ i, -1 < w i) → (∀ i, w i < M+1) → (∀ i, cdf q (M+1) (w i) = (1-q)*cdf q M (z i) + q*cdf q M (z i - d)) →
    ∑ i, w i ≤ M+1-t

theorem step_holds {m : ℕ} (hr : 3 ≤ r) (hqr : 1/(r:ℝ) ≤ q) (hq2 : q ≤ 1/2) (ht : 3*r < t)
    (hx : r*q-1 ≤ ((t:ℝ)-3*r)/m) : Step r t m q := by
  intro M d z w hM hMm hd0 hd hz hs hw hwM he
  have ht' : 3*(r:ℝ) < t := by exact_mod_cast ht
  have M0 : (0:ℝ) ≤ M := M.cast_nonneg
  refine scalar_step hr hqr hq2 ht' (hx.trans ?_) (by exact_mod_cast hM) hd0 hd hz hs hw hwM he
  have : (M:ℝ)+1 ≤ m := by exact_mod_cast hMm
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) this

theorem radius_sum (hq : 0 < q) (hq1 : q < 1) (ht : 2 ≤ t) {m : ℕ} (hK : Step r t m q) (n : ℕ) (htn : t ≤ n) :
    n ≤ m → ∀ G : Fin r → Family n, UnionBound (n-t) G → (∀ i, Downward (G i)) → (∀ i, Right (G i)) →
      (∀ i, (G i).Nonempty) → ∑ i, rad q (G i) ≤ n-t := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < 1-q := by linarith
  induction n, htn using Nat.le_induction with
  | base =>
    intro _ G hu hd hR hn
    have z (i) : G i = {∅} := by
      refine Subset.antisymm (fun X hX => ?_) (singleton_subset_iff.mpr (empty_mem (hd i) (hn i)))
      have := hu (fun j => if j = i then X else ∅) (fun j => by
        by_cases e : j = i
        · subst e; simpa using hX
        · simpa [e] using empty_mem (hd j) (hn j))
      have sub : X ⊆ univ.biUnion (fun j : Fin r => if j = i then X else ∅) := fun x hx =>
        mem_biUnion.mpr ⟨i,mem_univ _,by simpa using hx⟩
      have := (card_le_card sub).trans this
      rw [Nat.sub_self, Nat.le_zero, card_eq_zero] at this
      rw [this]; exact mem_singleton_self _
    have z' (i) : rad q (G i) = 0 := by
      rw [z i]
      exact rad_eq hq hq1 ⟨by norm_num,t.cast_nonneg⟩ (by rw [val_zero hq1,nu_point])
    simp [z']
  | succ M hM ih =>
    intro hn0 G hu hd hR hn
    replace ih := ih (by omega)
    have hM' : (t:ℝ) ≤ M := by exact_mod_cast hM
    have m0 : (0:ℝ) ≤ M := M.cast_nonneg
    rw [show M+1-t = M-t+1 by omega] at hu
    push_cast
    have sm := val_strict (q := q) (M := M+1) hq hq1
    have sm' := val_strict (q := q) (M := M) hq hq1
    have a0 (i) : (absent (G i)).Nonempty := ⟨∅,mem_absent.mpr (empty_mem (hd i) (hn i))⟩
    have U (i) := rad_spec hq hq1 (hd i).absent
    have V (i) := rad_spec hq hq1 (hd i).present
    have D (i) := rad_spec hq hq1 (hd i)
    have z0 (i) : 0 ≤ rad q (absent (G i)) := (U i).2.2.1 (a0 i)
    have low (i) : rad q (absent (G i)) - 1 ≤ rad q (present (G i)) :=
      shadow hq hq1 (hd i).absent (right_absent (hR i)) (a0 i) (hd i).present fun A hA j hj => erase_present (hR i) hA hj
    have le (i) : rad q (present (G i)) ≤ rad q (absent (G i)) := by
      refine (sm'.le_iff_le (V i).1 (U i).1).mp ?_
      rw [(V i).2.1, (U i).2.1]; exact nu_mono hq hq1 (hd i).nested
    have emp (i) (h : present (G i) = ∅) : rad q (absent (G i)) = 0 ∧ rad q (present (G i)) = -1 := by
      have := low i
      rw [h, rad_empty hq hq1] at this ⊢
      exact ⟨by linarith [z0 i],rfl⟩
    -- the triples with one present section
    have step (j) (hj : (present (G j)).Nonempty) := ih (fun i => if i = j then present (G i) else absent (G i)) (hu.sections j)
      (fun i => by split; exacts [(hd i).present, (hd i).absent])
      (fun i => by split; exacts [right_present (hR i), right_absent (hR i)])
      (fun i => by
        split
        · rename_i e; exact e ▸ hj
        · exact a0 i)
    have sumj (j) : ∑ i, rad q (if i = j then present (G i) else absent (G i)) =
        ∑ i, rad q (absent (G i)) - (rad q (absent (G j)) - rad q (present (G j))) := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => rad q (absent (G i))) (mem_univ j),
        sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]]
      simp only [ite_true]; ring
    -- a drop of exactly one keeps the radius
    have keep (i) (h : rad q (absent (G i)) - rad q (present (G i)) = 1) : rad q (G i) = rad q (absent (G i)) := by
      refine rad_eq hq hq1 ⟨by linarith [z0 i],by push_cast; linarith [(U i).1.2]⟩ ?_
      rw [val_pascal hq hq1 (z0 i) (U i).1.2, nu_split hq1, (U i).2.1, show rad q (absent (G i)) - 1 = rad q (present (G i)) by linarith, (V i).2.1]
    by_cases hall : ∀ i, present (G i) = ∅
    · have z (i) : rad q (G i) = 0 := by
        rw [keep i (by rw [(emp i (hall i)).1,(emp i (hall i)).2]; norm_num), (emp i (hall i)).1]
      simp only [z, sum_const_zero]
      linarith
    push Not at hall
    obtain ⟨j0,hj0⟩ := hall
    obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => rad q (absent (G i)) - rad q (present (G i))) ⟨j0,mem_univ _⟩
    replace hk (i) := hk i (mem_univ i)
    rcases lt_or_ge (rad q (absent (G k)) - rad q (present (G k))) 1 with hd1 | hd1
    · -- the scalar step
      set d := rad q (absent (G k)) - rad q (present (G k)) with hdef
      have hkn : (present (G k)).Nonempty := by
        by_contra hh
        rw [not_nonempty_iff_eq_empty] at hh
        have := emp k hh
        rw [hdef, this.1, this.2] at hd1; norm_num at hd1
      have hs := step k hkn
      rw [sumj k, ← hdef] at hs
      have hd0 : 0 ≤ d := sub_nonneg.mpr (le k)
      have zM (i) : rad q (absent (G i)) + 1 < M := by
        have := single_le_sum (f := fun i => rad q (absent (G i))) (fun j _ => z0 j) (mem_univ i)
        linarith
      have cc : ContinuousOn (cdf q ((M:ℝ)+1)) (Set.Ioo (-1) ((M:ℝ)+1)) := cdf_cont hq hq1
      have wex (i) : ∃ w ∈ Set.Icc (rad q (absent (G i))) (rad q (absent (G i)) + 1), cdf q ((M:ℝ)+1) w =
          (1-q)*cdf q M (rad q (absent (G i))) + q*cdf q M (rad q (absent (G i)) - d) := by
        have z := z0 i
        have zm := zM i
        refine intermediate_value_Icc (by linarith) (cc.mono fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩) ⟨?_,?_⟩
        · have p := val_pascal hq hq1 z (show rad q (absent (G i)) ≤ M by linarith)
          rw [val_mid (by linarith) (by push_cast; linarith), val_mid (by linarith) (by linarith)] at p
          push_cast at p
          rw [p, ← val_mid (q := q) (M := M) (x := rad q (absent (G i)) - d) (by linarith) (by linarith)]
          have := sm'.monotoneOn (show rad q (absent (G i)) - 1 ∈ Set.Icc (-1:ℝ) M from ⟨by linarith,by linarith⟩)
            (show rad q (absent (G i)) - d ∈ Set.Icc (-1:ℝ) M from ⟨by linarith,by linarith⟩) (by linarith)
          gcongr
        · rw [cdf_pascal hq hq1 (by linarith) zm, add_sub_cancel_right]
          have m := (cdf_strict (M := (M:ℝ)) hq hq1).monotoneOn
          have m1 := m (show rad q (absent (G i)) ∈ Set.Ioo (-1:ℝ) M from ⟨by linarith,by linarith⟩)
            (show rad q (absent (G i)) + 1 ∈ Set.Ioo (-1:ℝ) M from ⟨by linarith,by linarith⟩) (by linarith)
          have m2 := m (show rad q (absent (G i)) - d ∈ Set.Ioo (-1:ℝ) M from ⟨by linarith,by linarith⟩)
            (show rad q (absent (G i)) ∈ Set.Ioo (-1:ℝ) M from ⟨by linarith,by linarith⟩) (by linarith)
          gcongr
      choose w hw he using wex
      have key := hK M d _ w hM (by omega) hd0 hd1 z0 (by linarith)
        (fun i => by linarith [(hw i).1, z0 i]) (fun i => by linarith [(hw i).2, zM i]) he
      have up (i) : rad q (G i) ≤ w i := by
        refine (sm.le_iff_le (D i).1 ⟨by linarith [(hw i).1, z0 i],by push_cast; linarith [(hw i).2, zM i]⟩).mp ?_
        rw [(D i).2.1, val_mid (by linarith [(hw i).1, z0 i]) (by push_cast; linarith [(hw i).2, zM i])]
        push_cast
        rw [he, nu_split hq1, ← (U i).2.1, ← (V i).2.1, val_mid (by linarith [z0 i]) (by linarith [zM i]),
          ← val_mid (q := q) (M := M) (x := rad q (absent (G i)) - d) (by linarith [z0 i]) (by linarith [zM i])]
        have := sm'.monotoneOn (V i).1 (show rad q (absent (G i)) - d ∈ Set.Icc (-1:ℝ) M from
          ⟨by linarith [z0 i],by linarith [zM i]⟩) (by linarith [hk i])
        gcongr
      have := sum_le_sum fun i (_ : i ∈ univ) => up i
      linarith
    · -- every drop is one
      have one (i) : rad q (absent (G i)) - rad q (present (G i)) = 1 := le_antisymm (by linarith [low i]) (hd1.trans (hk i))
      have hs := step j0 hj0
      rw [sumj j0, one j0] at hs
      rw [sum_congr rfl fun i _ => keep i (one i)]
      linarith

/-- **Theorem 8.** `x i ∈ [-1, m]` are the radii of the rows. Only nonempty rows and the bound for the unions are
needed, no closure under subsets or shifts. -/
theorem cube {m : ℕ} (hr : 3 ≤ r) (hqr : 1/(r:ℝ) ≤ q) (hq2 : q ≤ 1/2) (ht : 3*r < t) (htm : t ≤ m)
    (hx : r*q-1 ≤ ((t:ℝ)-3*r)/m) {S : Fin r → Family m} (hS : UnionBound (m-t) S) (hn : ∀ i, (S i).Nonempty)
    {x : Fin r → ℝ} (xI : ∀ i, x i ∈ Set.Icc (-1:ℝ) m) (xv : ∀ i, val q m (x i) = nu q (S i)) :
    ∑ i, x i ≤ m-t := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hqr
  have hq1 : q < 1 := by linarith
  have hu : UnionBound (m-t) (fun i => down (S i)) := hS.downward
  obtain ⟨G,hG,hR⟩ := shift_exists (fun i => down (S i))
  obtain ⟨gu,gd,_⟩ := hG.invariants hu (fun i => down_closed _) (1:ℝ)
  have gw (i) : nu q (G i) = nu q (down (S i)) := by
    unfold nu; rw [(hG.invariants hu (fun i => down_closed _) (q/(1-q))).2.2 i]
  have gn (i) : (G i).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    have a := gw i
    rw [hh, nu_empty] at a
    exact (nu_pos hq hq1 ((hn i).mono (down_contains _))).ne a
  refine (sum_le_sum fun i _ => ?_).trans (radius_sum hq hq1 (by omega) (step_holds hr hqr hq2 ht hx) m htm le_rfl G gu gd hR gn)
  have R := rad_spec hq hq1 (gd i)
  refine ((val_strict hq hq1).le_iff_le (xI i) R.1).mp ?_
  rw [xv i, R.2.1, gw i]
  exact nu_mono hq hq1 (down_contains _)
end
end Corner.Cube
