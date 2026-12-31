module
public import AsymmetricCovering.FirstLine
public import AsymmetricCovering.BoardLaw
set_option synthInstance.maxSize 4096

/-! Indexing the first board by the same mark and reservation arrays as the second. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (W : Finset K)

abbrev Draw (I K : Type) := (I → Space I K → Bool) × (I → Space I K → Bool)
abbrev Pt (I K : Type) := I × Space I K
def reservations (s : Draw I K) (i : I) (x : Space I K) := s.1 i x = true
def marks (s : Draw I K) (i : I) (x : Space I K) := s.2 i x = true

def live (s : Draw I K) := firstSet F (reservations s) (marks s) (fun w : W => w.val)
def offers (s : Draw I K) :=
  firstOffers F (reservations s) (marks s) (fun w : W => w.val) (Fintype.card K)
def system (s : Draw I K) := (offers F W s).board univ (live F W s) (fun _ => ())

def lineSample (s : Draw I K) (x : Pt I K) (a : A) : Sample I K :=
  (s.2 x.1,fun b => s.1 x.1 (x.2 + ray F a b))

theorem live_point (s : Draw I K) (x : Pt I K) (hv : Sum.inl x ∈ (system F W s).live) :
    ¬ reservations s x.1 x.2 ∧ absent (singles F x.2) (s.2 x.1) := by
  have h : ¬ reservations s x.1 x.2 ∧ ∀ a, ¬ marks s x.1 (foot F a x.2) :=
    (mem_filter.mp hv).2
  refine ⟨h.1,?_⟩
  simpa [absent,singles,marks] using h.2

theorem point_index (s : Draw I K) (x : Pt I K) (hv : Sum.inl x ∈ (system F W s).live) :
    (system F W s).deg (.inl x) = ∑ w ∈ W, indicator F x.2 (s.2 x.1) w := by
  have hr := (live_point F W s x hv).1
  unfold system offers firstOffers live
  rw [Web.initial_point,← sum_attach W (indicator F x.2 (s.2 x.1))]
  refine sum_congr rfl fun w _ => ?_
  unfold Web.eligible indicator
  congr 1
  apply propext
  exact (eligibility F (reservations s) s.2 (fun w : W => w.val) x.1 x.2 w).trans
    (and_iff_right hr)

theorem live_line (s : Draw I K) (x : Pt I K) (w : W) (a : A) (hx : first x.2 = 0)
    (hv : Sum.inr (w,a,x) ∈ (system F W s).live) :
    absent (fixedTests F x.2 w.val a) (s.2 x.1) := by
  have h : ¬ marks s x.1 x.2 ∧ ∀ b, F.row a ≠ F.row b →
      ¬ marks s x.1 (mark F a b x.2 w.val) := (mem_filter.mp hv).2
  rw [line_iff]
  simpa [marks,foot,hx] using h

omit [DecidableEq A] [Fintype K] in
theorem remaining_iff (z : Space I K) (w : K) (a : A) (m : Space I K → Bool)
    (ha : absent (fixedTests F z w a) m) (b : K) :
    absent (allTests F (z + ray F a b) w) m ↔ absent (remaining F z w a b) m := by
  constructor
  · exact fun h y hy => h y (mem_sdiff.mp hy).1
  intro h y hy
  by_cases he : y ∈ fixedTests F z w a
  · exact ha y he
  exact h _ (mem_sdiff.mpr ⟨hy,he⟩)

theorem line_index (s : Draw I K) (x : Pt I K) (w : W) (a : A) (hx : first x.2 = 0)
    (hv : Sum.inr (w,a,x) ∈ (system F W s).live) :
    (system F W s).deg (.inr (w,a,x)) =
      ∑ b, lineX F x.2 w.val a (lineSample F s x a) b := by
  have ha := live_line F W s x w a hx hv
  unfold system offers firstOffers live
  rw [Web.initial_line,fiber F a x hx,sum_image]
  · refine sum_congr rfl fun b _ => ?_
    unfold Web.eligible lineX
    congr 1
    apply propext
    refine (eligibility F (reservations s) s.2 (fun w : W => w.val) x.1
      (x.2 + ray F a b) w).trans ?_
    rw [remaining_iff F x.2 w.val a _ ha b,and_comm]
    simp only [reservations,lineSample,Bool.not_eq_true]
  · intro b _ v _ he
    exact ray_inj F a (add_left_cancel (congrArg Prod.snd he))

end
end AsymmetricCovering.Geometry.First
