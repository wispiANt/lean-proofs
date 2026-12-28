module

public import Joined.Location.OperationPathCap
public import Joined.Location.UniformInsertionOrder

@[expose] public section

namespace Window.Location

open Finset

def transportTest {a b : ℕ} (h : a = b) (f : Test a) : Test b := h ▸ f

private theorem transport_test_shifted {a b d : ℕ} (h : a = b) (f : Test a)
    (hf : ShiftedTest (d := d) f) : ShiftedTest (d := d) (transportTest h f) := by
  subst b
  exact hf

private theorem transport_test_order {a b d : ℕ} (h : a = b) (f g : Test a)
    (hf : ∀ X ∈ slice a d, f X ≤ g X) :
    ∀ X ∈ slice b d, transportTest h f X ≤ transportTest h g X := by
  subst b
  exact hf

private theorem insertion_transport {a b k : ℕ} (e : a = b) (f : Test a) :
    insertionTest (n := k) (transportTest e f) = insertionTest f := by
  subst b
  rfl

private theorem transport_eq_insertion {a b : ℕ} (e : a = b) (f : Test a) :
    transportTest e f = insertionTest f := by
  subst b
  exact (insertion_test_self f).symm

noncomputable def contractionStep {M h : ℕ} (j : ℕ)
    (w : Fin (M+(h-(j+1))+1) → ℝ) (f : Test (M+(h-j))) : Test (M+(h-(j+1))) :=
  if hj : j < h then
    weightedContraction w (transportTest (by omega) f)
  else transportTest (by omega) f

noncomputable def contractionPath {M h : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ) (f : Test (M+h)) (j : ℕ) :
    Test (M+(h-j)) :=
  _root_.Location.operationPath (Ω := fun k => Row (M+(h-k)))
    (fun k => contractionStep k (w k)) f j

noncomputable def uniformContractionPath {M h : ℕ} (f : Test (M+h)) (j : ℕ) :
    Test (M+(h-j)) :=
  _root_.Location.operationPath (Ω := fun k => Row (M+(h-k))) (fun _ => insertionTest) f j

/-- The uniform contraction path is exactly one uniform insertion at
each stage, including the start and the end of the path. -/
theorem uniform_contraction_path_eq_insertion {M h : ℕ} (f : Test (M+h)) (j : ℕ) :
    uniformContractionPath (M := M) (h := h) f j = insertionTest f := by
  induction j with
  | zero =>
    change f = insertionTest (n := M+h) f
    exact (insertion_test_self f).symm
  | succ j ih =>
    change insertionTest (uniformContractionPath (M := M) (h := h) f j) = _
    rw [ih]
    exact insertion_test_composition (Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.le_succ j) h) M)
      (Nat.add_le_add_left (Nat.sub_le h j) M) f

/-- One contraction step preserves the shifted class. -/
theorem contraction_step_shifted {M h d : ℕ} (j : ℕ)
    (w : Fin (M+(h-(j+1))+1) → ℝ)
    (hN : ∀ k, 0 ≤ w k) (hMass : ∑ k,w k = 1)
    (f : Test (M+(h-j))) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (contractionStep j w f) := by
  unfold contractionStep
  split
  · exact weighted_contraction_shifted w hN hMass _ (transport_test_shifted _ f hf)
  · exact transport_test_shifted _ f hf

/-- Along the contraction leg the weighted test is close to the
uniform pullback, controlled by the final gain on the leg. -/
theorem weighted_contraction_path_l1_le {M h d : ℕ} (hd : d ≤ M)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1)
    (hN : ∀ j k, 0 ≤ w j k) (hW : ∀ j, Antitone (w j))
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) (n : ℕ) :
    ∀ j ≤ n, expectation (slice (M+(h-j)) d) (fun X =>
      |contractionPath w f j X-insertionTest f X|) ≤
      expectation (slice (M+(h-n)) d) (contractionPath w f n)-expectation (slice (M+h) d) f := by
  let N j := M+(h-j)
  let op (j : ℕ) (g : Test (N j)) : Test (N (j+1)) := contractionStep j (w j) g
  let op₀ (j : ℕ) (g : Test (N j)) : Test (N (j+1)) := insertionTest g
  have hLe (j : ℕ) : N (j+1) ≤ N j := Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.le_succ j) h) M
  have hd' (j : ℕ) : d ≤ N j := hd.trans (Nat.le_add_right _ _)
  have hP (j : ℕ) (g : Test (N j)) (hg : ShiftedTest (d := d) g) : ShiftedTest (d := d) (op j g) :=
    contraction_step_shifted j (w j) (hN j) (hMass j) g hg
  have hMono (j : ℕ) (g g' : Test (N j)) (hgg : ∀ X ∈ slice (N j) d, g X ≤ g' X)
      (X : Row (N (j+1))) (hX : X ∈ slice (N (j+1)) d) : op j g X ≤ op j g' X := by
    unfold op contractionStep
    split
    · exact weighted_contraction_mono (w j) (hN j) _ _ (transport_test_order _ g g' hgg) X hX
    · exact transport_test_order _ g g' hgg X hX
  have hDom (j : ℕ) (g : Test (N j)) (hg : ShiftedTest (d := d) g)
      (X : Row (N (j+1))) (hX : X ∈ slice (N (j+1)) d) : op₀ j g X ≤ op j g X := by
    unfold op contractionStep
    split
    · rename_i hj
      have he : N j = N (j+1)+1 := by unfold N; omega
      have h₀ := weighted_contraction_dominates_uniform (w j) (hW j) (hMass j)
        (transportTest he g) (transport_test_shifted he g hg) X hX
      rw [uniform_contraction_eq_insertion,insertion_transport] at h₀
      exact h₀
    · rw [transport_eq_insertion]
  have hh := _root_.Location.operation_path_l1_le_of_class (fun j => slice (N j) d)
    op op₀ f n (fun _ g => ShiftedTest (d := d) g) hf hP
    (fun j g hg => insertion_test_shifted (hLe j) g hg) hMono hDom
    (fun j g => insertion_test_mean (hd' (j+1)) (hLe j) g)
  intro j hj
  rw [← uniform_contraction_path_eq_insertion (M := M) (h := h) f j]
  exact hh j hj

end Window.Location

namespace Window.Location

open Finset

private theorem weighted_contraction_transport_step_le {a b d : ℕ} (he : a = b+1)
    (w : Fin (b+1) → ℝ) (hw : ∀ z, 0 ≤ w z) (hMass : ∑ z,w z = 1)
    (f : Test a) (X : Row b) (hX : X.card = d) (C : ℝ)
    (hC : ∀ (Y : Row a) (hY : Y.card = d),
      (∀ j, (Y.orderEmbOfFin hY j).val ≤ (X.orderEmbOfFin hX j).val+1) → f Y ≤ C) :
    weightedContraction w (transportTest he f) X ≤ C := by
  subst a
  exact weighted_contraction_step_le w hw hMass f X hX C hC

private theorem transport_step_le {a b d : ℕ} (he : a = b) (f : Test a)
    (X : Row b) (hX : X.card = d) (C : ℝ)
    (hC : ∀ (Y : Row a) (hY : Y.card = d),
      (∀ k, (Y.orderEmbOfFin hY k).val ≤ (X.orderEmbOfFin hX k).val) → f Y ≤ C) :
    transportTest he f X ≤ C := by
  subst a
  exact hC X hX fun _ => le_rfl

private theorem contraction_step_le {M h d : ℕ} (j : ℕ)
    (w : Fin (M+(h-(j+1))+1) → ℝ) (hw : ∀ z, 0 ≤ w z) (hMass : ∑ z,w z = 1)
    (f : Test (M+(h-j))) (X : Row (M+(h-(j+1)))) (hX : X.card = d) (C : ℝ)
    (hC : ∀ (Y : Row (M+(h-j))) (hY : Y.card = d),
      (∀ k, (Y.orderEmbOfFin hY k).val ≤
        (X.orderEmbOfFin hX k).val+(if j < h then 1 else 0)) → f Y ≤ C) :
    contractionStep j w f X ≤ C := by
  unfold contractionStep
  split
  · rename_i hj
    simp only [hj,ite_true] at hC
    exact weighted_contraction_transport_step_le _ w hw hMass f X hX C hC
  · rename_i hj
    simp only [hj,ite_false] at hC
    exact transport_step_le _ f X hX C (fun Y hY h => hC Y hY (fun k => by simpa only [Nat.add_zero] using h k))

private theorem contraction_step_count {h j : ℕ} (hj : j ≤ h) :
    (∑ k ∈ range j, if k < h then 1 else 0) = j := by
  calc
    _ = ∑ _ ∈ range j, 1 := sum_congr rfl fun k hk => ite_eq_left ((mem_range.mp hk).trans_le hj)
    _ = _ := by simp

/-- After any number of contractions up to the prescribed length,
the weighted test is bounded by that many rightward displacements. -/
theorem weighted_contraction_path_capped {M h d : ℕ} (hd : d ≤ M+h)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1)
    (hN : ∀ j k, 0 ≤ w j k)
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) :
    ∀ j ≤ h, ∀ (X : Row (M+(h-j))) (hX : X.card = d),
      contractionPath w f j X ≤ f (cappedPlacementRow hd j X hX) := by
  have hh := operation_path_capped (N := fun j => M+(h-j)) (h := fun j => if j < h then 1 else 0) hd
    (fun j => contractionStep j (w j)) f hf
    (fun j g X hX B hB => contraction_step_le j (w j) (hN j) (hMass j) g X hX B hB)
  intro j hj X hX
  have he := hh j X hX
  rw [contraction_step_count hj] at he
  exact he

end Window.Location

namespace Window.Location

open Finset

noncomputable def contractionPathFinal {M h : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ) (f : Test (M+h)) : Test M :=
  transportTest (by rw [Nat.sub_self,Nat.add_zero]) (contractionPath w f h)

theorem contraction_path_final_shifted {M h d : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k)
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (contractionPathFinal w f) := by
  have hShift (j : ℕ) : ShiftedTest (d := d) (contractionPath w f j) := by
    induction j with
    | zero => exact hf
    | succ j ih => exact contraction_step_shifted j (w j) (hN j) (hMass j) _ ih
  exact transport_test_shifted _ _ (hShift h)

private theorem transport_test_capped {l m n d : ℕ} (he : l = m) (hd : d ≤ n)
    (h : ℕ) (g : Test l) (f : Test n)
    (hC : ∀ (X : Row l) (hX : X.card = d), g X ≤ f (cappedPlacementRow hd h X hX)) :
    ∀ (X : Row m) (hX : X.card = d), transportTest he g X ≤ f (cappedPlacementRow hd h X hX) := by
  subst m
  exact hC

theorem contraction_path_final_capped {M h d : ℕ} (hd : d ≤ M+h)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k)
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f)
    (X : Row M) (hX : X.card = d) :
    contractionPathFinal w f X ≤ f (cappedPlacementRow hd h X hX) :=
  transport_test_capped _ hd h _ f (weighted_contraction_path_capped hd w hMass hN f hf h le_rfl) X hX

private theorem transport_test_loss {l m d : ℕ} (he : l = m) (f g : Test l) :
    expectation (slice m d) (fun X => |transportTest he f X-transportTest he g X|) =
      expectation (slice l d) (fun X => |f X-g X|) := by
  subst m
  rfl

private theorem transport_test_mean {l m d : ℕ} (he : l = m) (f : Test l) :
    expectation (slice m d) (transportTest he f) = expectation (slice l d) f := by
  subst m
  rfl

private theorem transport_insertion {l m n : ℕ} (he : l = m) (f : Test n) :
    transportTest he (insertionTest (n := l) f) = insertionTest (n := m) f := by
  subst m
  rfl

theorem contraction_path_final_l1_le {M h d : ℕ} (hd : d ≤ M)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k) (hW : ∀ j, Antitone (w j))
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) :
    expectation (slice M d) (fun X => |contractionPathFinal w f X-insertionTest f X|) ≤
      expectation (slice M d) (contractionPathFinal w f)-expectation (slice (M+h) d) f := by
  let e : M+(h-h) = M := by rw [Nat.sub_self,Nat.add_zero]
  have hh := weighted_contraction_path_l1_le hd w hMass hN hW f hf h h le_rfl
  rw [← transport_test_loss (d := d) e,← transport_test_mean (d := d) e,transport_insertion] at hh
  exact hh

end Window.Location

namespace Window.Location

open Finset

/-- A contraction stage in the canonical one-step coordinate type. -/
noncomputable def contractionStage {M h : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ) (f : Test (M+h))
    (j : ℕ) (hj : j < h) : Test (M+(h-(j+1))+1) :=
  transportTest (by omega) (contractionPath w f j)

theorem contraction_stage_shifted {M h d : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k)
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) (j : ℕ) (hj : j < h) :
    ShiftedTest (d := d) (contractionStage w f j hj) := by
  have hShift (k : ℕ) : ShiftedTest (d := d) (contractionPath w f k) := by
    induction k with
    | zero => exact hf
    | succ k ih => exact contraction_step_shifted k (w k) (hN k) (hMass k) _ ih
  exact transport_test_shifted _ _ (hShift j)

/-- The exact weighted contraction gain expressed at the actual
intermediate test, with the mean before the step in the path's type. -/
theorem contraction_stage_gain {M h d : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ) (hMass : ∀ j, ∑ k,w j k = 1)
    (f : Test (M+h)) (j : ℕ) (hj : j < h) :
    let k := M+(h-(j+1))
    let p := (d:ℝ)/(k+1:ℕ)
    let b := _root_.Location.regressionCoeff (univ : Row (k+1)) d (contractionStage w f j hj)
    √(2*Real.pi)*(expectation (slice k d) (contractionPath w f (j+1))-
      expectation (slice (M+(h-j)) d) (contractionPath w f j)) =
      -(p/(1-p))*(∑ z,w j z*b z) := by
  intro k p b
  have hstep : contractionPath w f (j+1) = weightedContraction (w j) (contractionStage w f j hj) := by
    change contractionStep j (w j) (contractionPath w f j) = _
    simp only [contractionStep,dite_eq_left hj,contractionStage]
  have hmean : expectation (slice (k+1) d) (contractionStage w f j hj) =
      expectation (slice (M+(h-j)) d) (contractionPath w f j) :=
    transport_test_mean _ _
  have he := weighted_contraction_gain (M := k) hd (hdM.trans (Nat.le_add_right _ _))
    (w j) (hMass j) (contractionStage w f j hj)
  dsimp only at he
  rw [← hstep,hmean] at he
  simpa only [p,Nat.cast_add,Nat.cast_one,b] using he

/-- Uniform comparison for the intermediate test in the canonical
one-step coordinate type. -/
theorem contraction_stage_l1_le {M h d : ℕ} (hd : d ≤ M)
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ)
    (hMass : ∀ j, ∑ k,w j k = 1) (hN : ∀ j k, 0 ≤ w j k) (hW : ∀ j, Antitone (w j))
    (f : Test (M+h)) (hf : ShiftedTest (d := d) f) (j : ℕ) (hj : j < h) :
    expectation (slice (M+(h-(j+1))+1) d) (fun X =>
      |contractionStage w f j hj X-insertionTest f X|) ≤
      expectation (slice M d) (contractionPathFinal w f)-expectation (slice (M+h) d) f := by
  let e : M+(h-j) = M+(h-(j+1))+1 := by omega
  have hFit := weighted_contraction_path_l1_le hd w hMass hN hW f hf h j hj.le
  rw [← transport_test_loss (d := d) e,transport_insertion] at hFit
  have hMean : expectation (slice M d) (contractionPathFinal w f) =
      expectation (slice (M+(h-h)) d) (contractionPath w f h) :=
    transport_test_mean _ _
  rw [hMean]
  exact hFit

end Window.Location

namespace Window.Location

theorem contraction_path_final_mean {M h d : ℕ}
    (w : (j : ℕ) → Fin (M+(h-(j+1))+1) → ℝ) (f : Test (M+h)) :
    expectation (slice M d) (contractionPathFinal w f) =
      expectation (slice (M+(h-h)) d) (contractionPath w f h) :=
  transport_test_mean _ _

end Window.Location
