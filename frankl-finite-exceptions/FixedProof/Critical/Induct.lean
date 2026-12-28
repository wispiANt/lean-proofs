module

public import FixedProof.Critical.Radius

@[expose] public section

/-! The loss of radius for the sets that lose one label, and the bound for the sum of the radii of `r`
families that satisfy a bound for the unions, by induction on the number of labels. -/
open Finset MEF
namespace Critical
noncomputable section
variable {q : ℝ} {n r t u : ℕ}

theorem right_absent {G : Family (n+1)} (h : Right G) : Right (absent G) := by
  intro A hA i hi j hij hj
  have := h _ (mem_absent.mp hA) i.castSucc (cast_in.mpr hi) j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) (fun h => hj (cast_in.mp h))
  refine mem_absent.mpr ?_
  convert this using 1
  simp [liftSet, map_insert, map_erase]

theorem right_present {G : Family (n+1)} (h : Right G) : Right (present G) := by
  intro A hA i hi j hij hj
  have := h _ (mem_present.mp hA) i.castSucc (mem_insert_of_mem (cast_in.mpr hi)) j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    (fun h => (mem_insert.mp h).elim (Fin.castSucc_ne_last j) fun h => hj (cast_in.mp h))
  refine mem_present.mpr ?_
  convert this using 1
  ext x
  refine Fin.lastCases ?_ (fun x => ?_) x
  · simp [withLast, (Fin.castSucc_ne_last _).symm]
  · simp [withLast, liftSet, Fin.castSucc_ne_last]

/-- The union of the sections lies in the shadow relation: an element of `absent G` loses a label. -/
theorem erase_present {G : Family (n+1)} (hr : Right G) {A : PointSet n} (hA : A ∈ absent G) {i : Fin n} (hi : i ∈ A) :
    A.erase i ∈ present G := by
  have := hr _ (mem_absent.mp hA) i.castSucc (cast_in.mpr hi) (Fin.last n) (Fin.castSucc_lt_last i) (last_out _)
  refine mem_present.mpr ?_
  convert this using 1
  simp [withLast, liftSet, map_erase]

/-- **The loss of radius is at most one.** -/
theorem shadow (hq : 0 < q) (hq1 : q < 1) : ∀ {n : ℕ} {U V : Family n}, Downward U → Right U → U.Nonempty →
    Downward V → (∀ A ∈ U, ∀ i ∈ A, A.erase i ∈ V) → rad q U - 1 ≤ rad q V := by
  have hp : 0 < 1-q := by linarith
  intro n
  induction n with
  | zero =>
    intro U V dU rU nU dV h
    have a := (rad_spec hq hq1 dU).1.2
    have b := (rad_spec hq hq1 dV).1.1
    push_cast at a; linarith
  | succ m ih =>
    intro U V dU rU nU dV h
    have sm := val_strict (q := q) (M := m+1) hq hq1
    have sm' := val_strict (q := q) (M := m) hq hq1
    have m0 : (0:ℝ) ≤ m := m.cast_nonneg
    obtain ⟨uI,ue,u0,u1⟩ := rad_spec hq hq1 dU
    obtain ⟨vI,ve,v0,v1⟩ := rad_spec hq hq1 dV
    push_cast at uI vI u1 v1
    suffices hs : val q (m+1) (rad q U - 1) ≤ nu q V by
      rw [← ve] at hs
      exact (sm.le_iff_le ⟨by linarith [u0 nU],by push_cast; linarith [uI.2]⟩ (by push_cast; exact vI)).mp hs
    by_cases hu : U = univ
    · have : (univ : Family (m+1)).erase univ ⊆ V := by
        intro A hA
        obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
          by_contra! hh; exact (mem_erase.mp hA).1 (eq_univ_iff_forall.mpr hh)
        have := h (insert i A) (by rw [hu]; exact mem_univ _) i (mem_insert_self _ _)
        rwa [erase_insert hi] at this
      refine le_trans ?_ (nu_mono hq hq1 this)
      rw [nu_top hq1, ← val_last hq hq1]
      exact sm.monotoneOn ⟨by linarith [u0 nU],by push_cast; linarith [uI.2]⟩ ⟨by linarith,by push_cast; linarith⟩ (by linarith [uI.2])
    have a0 : (absent U).Nonempty := ⟨∅,mem_absent.mpr (empty_mem dU nU)⟩
    obtain ⟨xI,xe,x0,x1⟩ := rad_spec hq hq1 dU.absent
    obtain ⟨yI,ye,y0,y1⟩ := rad_spec hq hq1 dU.present
    have xy := ih dU.absent (right_absent rU) a0 dU.present fun A hA i hi => erase_present rU hA hi
    have s1 : present U ⊆ absent V := by
      intro A hA
      have := h _ (mem_present.mp hA) (Fin.last m) (mem_insert_self _ _)
      rw [withLast, erase_insert (last_out _)] at this
      exact mem_absent.mpr this
    rw [nu_split hq1 V]
    rcases (present U).eq_empty_or_nonempty with hP | hP
    · rw [hP, rad_empty hq hq1] at xy
      have hx : rad q (absent U) = 0 := by linarith [x0 a0]
      have : rad q U = 0 := by
        refine rad_eq hq hq1 ⟨by norm_num,by push_cast; linarith⟩ ?_
        rw [nu_split hq1, hP, nu_empty, ← xe, hx, val_pascal hq hq1 le_rfl m0, zero_sub, val_bot]
      rw [this, zero_sub, val_bot]
      have nn {k : ℕ} (G : Family k) : 0 ≤ nu q G := by rw [← nu_empty (q := q) (n := k)]; exact nu_mono hq hq1 (empty_subset _)
      have := nn (absent V); have := nn (present V); positivity
    have hne : present U ≠ univ := by
      intro e
      apply hu
      have := e ▸ mem_univ (univ : PointSet m)
      refine eq_univ_iff_forall.mpr fun Y => dU _ (mem_present.mp this) _ ?_
      intro z _
      refine Fin.lastCases ?_ (fun z => ?_) z
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (cast_in.mpr (mem_univ _))
    have yl := y1 hne
    have y00 := y0 hP
    have s2 := ih dU.present (right_present rU) hP dV.present fun A hA i hi => by
      have := h _ (mem_present.mp hA) i.castSucc (mem_insert_of_mem (cast_in.mpr hi))
      refine mem_present.mpr ?_
      convert this using 1
      rw [withLast, withLast, erase_insert_of_ne (Fin.castSucc_ne_last i).symm]
      simp [liftSet, map_erase]
    obtain ⟨wI,we,_,_⟩ := rad_spec hq hq1 dV.present
    have top : nu q U ≤ val q (m+1) (rad q (present U)+1) := by
      rw [nu_split hq1, val_pascal hq hq1 (by linarith) (by linarith), add_sub_cancel_right, ← xe, ← ye]
      have := sm'.monotoneOn xI (show rad q (present U) + 1 ∈ Set.Icc (-1:ℝ) m from ⟨by linarith,by linarith⟩) (by linarith)
      gcongr
    have bot : val q (m+1) (rad q (present U)) ≤ (1-q)*nu q (absent V) + q*nu q (present V) := by
      rw [val_pascal hq hq1 y00 yI.2, ye, ← we]
      have := sm'.monotoneOn (show rad q (present U) - 1 ∈ Set.Icc (-1:ℝ) m from ⟨by linarith,by linarith⟩) wI s2
      have := nu_mono hq hq1 s1
      gcongr
    rw [← ue] at top
    have := (sm.le_iff_le (by push_cast; exact uI) (show rad q (present U) + 1 ∈ Set.Icc (-1:ℝ) ((m+1:ℕ):ℝ) from ⟨by linarith,by push_cast; linarith⟩)).mp top
    exact (sm.monotoneOn ⟨by linarith [u0 nU],by push_cast; linarith [uI.2]⟩ ⟨by linarith,by push_cast; linarith⟩ (by linarith)).trans bot
end
end Critical
