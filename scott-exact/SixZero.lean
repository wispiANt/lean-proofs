module

public import SixZeroCell

@[expose] public section

/-! Conditional zero-index check by a finite reverse scan.
Rows run from right to left, with analytic bounds on either side.
A fixed reference u may be chosen below every conditional ceiling.
The carry is the affine cost of whole rows plus the positive part of
the affine cost of the last row. Adding the positive part for the first
row tests all four choices of empty or full end pieces. -/
open Set
noncomputable section
namespace TwoColours.Zero
variable {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {B u U₀ a b e l p q : ℝ} {ws : List Row}

/-- The leftmost and rightmost regions need no density estimates. -/
structure Start (C : Clock r) (R : ℝ → ℝ) (z : Prices) (m : ℝ → ℝ)
    (B u U₀ a : ℝ) : Prop where
  nn : 0 ≤ u
  below : u ≤ U₀
  early : ∀ v ∈ Ioo (0:ℝ) a, singleM C m 0 v ≤ U₀
  late : ∀ q ∈ Ioo (0:ℝ) 1, U₀ + singleLate C R z 0 q ≤ B

/-- For each proposed ceiling U it suffices to test late arguments
above the lower endpoint of the starting row. -/
inductive Grid (C : Clock r) (R dh m : ℝ → ℝ) (z : Prices) (B u a : ℝ) :
    ℝ → List Row → Prop where
  | nil : Grid C R dh m z B u a a []
  | push {w : Row} {rows : List Row} (hw : Covers C dh m w) (hu : u ≤ w.U)
      (late : ∀ q ∈ Ioo (0:ℝ) 1, w.a ≤ q → w.U + singleLate C R z 0 q ≤ B)
      (rest : Grid C R dh m z B u a w.a rows) :
      Grid C R dh m z B u a w.b (w::rows)

/-- With the final cell already fixed, consider every possible start. -/
def scan (u U₀ e : ℝ) (carry : ℝ → ℝ) : List Row → Prop
  | [] => carry U₀ ≤ 0
  | w::rows => max 0 (w.increment e u w.U) + carry w.U ≤ 0 ∧
      scan u U₀ e (fun t => w.increment e u t + carry t) rows

/-- Consider each possible final cell. The first conjunct treats the
case where both endpoints lie in that same cell. -/
def tests (u U₀ : ℝ) : List Row → Prop
  | [] => True
  | w::rows => w.M ≤ w.U ∧
      scan u U₀ w.a (fun t => max 0 (w.increment w.a u t)) rows ∧ tests u U₀ rows

variable (h : Context C R z dh dy m) (start : Start C R z m B u U₀ a)
include h start

lemma scan_sound (grid : Grid C R dh m z B u a b ws)
    (hl : 0 < l) (hlb : l ≤ b) (hbp : b ≤ p) (hp : p < 1)
    (hlq : l ≤ q) (hq : q < 1) (he : e ≤ p)
    {carry : ℝ → ℝ} (hc : ∀ t, u ≤ t → cost C dh m p t b p ≤ carry t)
    (ok : scan u U₀ e carry ws) :
    zeroCost C dh m l p + singleLate C R z 0 q ≤ B := by
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlq,hq⟩
  induction grid generalizing carry with
  | nil =>
    refine le_trans (add_le_add_left
      (average h hl (hlb.trans hbp) hp (start.nn.trans start.below) ?_) _)
      (start.late _ hq')
    rw [split h hl hlb hbp hp]
    have h₁ := nonpos h (t := U₀) hl hlb hbp hp
      (fun v hv => start.early v ⟨hl.trans hv.1,hv.2⟩)
    exact add_nonpos h₁ ((hc _ start.below).trans ok)
  | @push w rows hw hu late rest ih =>
    rw [scan] at ok
    have hwp := hw.ord.trans hbp
    rcases le_total l w.a with hla|hal
    · refine ih hla hwp ?_ ok.2
      intro t ht
      rw [split h hw.pos hw.ord hbp hp]
      exact add_le_add (cell h hw ht he hp le_rfl hw.ord le_rfl hbp) (hc t ht)
    refine le_trans (add_le_add_left
      (average h hl (hlb.trans hbp) hp (start.nn.trans hu) ?_) _)
      (late _ hq' (hal.trans hlq))
    rw [split h hl hlb hbp hp]
    exact (add_le_add (partial_cell h hw hu he hp hal hlb le_rfl hbp)
      (hc _ hu)).trans ok.1

lemma tests_sound (grid : Grid C R dh m z B u a b ws)
    (hl : 0 < l) (hlp : l ≤ p) (hpb : p ≤ b) (hp : p < 1)
    (hlq : l ≤ q) (hq : q < 1) (ok : tests u U₀ ws) :
    zeroCost C dh m l p + singleLate C R z 0 q ≤ B := by
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlq,hq⟩
  induction grid with
  | nil =>
    refine le_trans (add_le_add_left
      (average h hl hlp hp (start.nn.trans start.below) ?_) _) (start.late _ hq')
    exact nonpos h hl hlp le_rfl hp
      (fun v hv => start.early v ⟨hl.trans hv.1,hv.2.trans_le hpb⟩)
  | @push w rows hw hu late rest ih =>
    rw [tests] at ok
    rcases le_total p w.a with hpa|hap
    · exact ih hpa ok.2.2
    rcases le_total l w.a with hla|hal
    · refine scan_sound h start rest hl hla hap hp hlq hq hap ?_ ok.2.1
      exact fun _ ht => partial_cell h hw ht hap hp le_rfl hap hpb le_rfl
    refine le_trans (add_le_add_left
      (average h hl hlp hp (start.nn.trans hu) ?_) _) (late _ hq' (hal.trans hlq))
    exact nonpos h hl hlp le_rfl hp fun v hv =>
      (hw.data v ⟨hal.trans_lt hv.1,hv.2.trans_le hpb⟩).2.1.trans ok.1

/-- Discharges the zero field of SingleTest, including endpoints at joins.
The last scan accounts for p beyond the table, where M is uniformly small. -/
theorem conditional_zero (grid : Grid C R dh m z B u a b ws)
    (right : ∀ v ∈ Ioo b (1:ℝ), singleM C m 0 v ≤ u)
    (ok : tests u U₀ ws)
    (last : scan u U₀ b (fun _ => 0) ws) :
    ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R z 0 q ≤ B := by
  intro l p q hl hlp hp hlq hq
  rcases le_total p b with hpb|hbp
  · exact tests_sound h start grid hl hlp hpb hp hlq hq ok
  rcases le_total l b with hlb|hbl
  · refine scan_sound h start grid hl hlb hbp hp hlq hq hbp ?_ last
    exact fun _ ht => nonpos h (hl.trans_le hlb) hbp le_rfl hp fun v hv =>
      (right v ⟨hv.1,hv.2.trans hp⟩).trans ht
  refine le_trans (add_le_add_left
    (average h hl hlp hp (start.nn.trans start.below) ?_) _)
    (start.late _ ⟨hl.trans_le hlq,hq⟩)
  exact nonpos h hl hlp le_rfl hp fun v hv =>
    (right v ⟨hbl.trans_lt hv.1,hv.2.trans hp⟩).trans start.below


/-! Linear work per final row. Evaluate the cost of all full rows at
the reference u and save their lower mass separately. Only the two
possibly partial rows use a positive part. -/

def Row.mass (w : Row) := w.d*(w.b-w.a)

def sweep (u U₀ e : ℝ) (last : ℝ → ℝ) (x y : ℝ) : List Row → Prop
  | [] => last U₀ + x - (U₀-u)*y ≤ 0
  | w::rows =>
    max 0 (w.increment e u w.U) + (last w.U + x - (w.U-u)*y) ≤ 0 ∧
    sweep u U₀ e last (x + w.increment e u u) (y + w.mass) rows

def ready (u U₀ : ℝ) : List Row → Prop
  | [] => True
  | w::rows => w.M ≤ w.U ∧
      sweep u U₀ w.a (fun t => max 0 (w.increment w.a u t)) 0 0 rows ∧ ready u U₀ rows

omit h start in
lemma sweep_sound {last : ℝ → ℝ} {x y : ℝ} (ok : sweep u U₀ e last x y ws) :
    scan u U₀ e (fun t => last t + x - (t-u)*y) ws := by
  induction ws generalizing x y with
  | nil => exact ok
  | cons w rows ih =>
    rw [sweep] at ok
    rw [scan]
    refine ⟨ok.1,?_⟩
    have he : (fun t => w.increment e u t + (last t + x - (t-u)*y)) =
        (fun t => last t + (x + w.increment e u u) - (t-u)*(y+w.mass)) := by
      funext t
      unfold Row.increment Row.slope Row.mass
      ring
    rw [he]
    exact ih ok.2

omit h start in
lemma ready_sound (ok : ready u U₀ ws) : tests u U₀ ws := by
  induction ws with
  | nil => trivial
  | cons w rows ih =>
    rw [ready] at ok
    refine ⟨ok.1,?_,ih ok.2.2⟩
    simpa only [add_zero,mul_zero,sub_zero] using sweep_sound ok.2.1

theorem checked (grid : Grid C R dh m z B u a b ws)
    (right : ∀ v ∈ Ioo b (1:ℝ), singleM C m 0 v ≤ u)
    (ok : ready u U₀ ws)
    (last : sweep u U₀ b (fun _ => 0) 0 0 ws) :
    ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R z 0 q ≤ B := by
  apply conditional_zero h start grid right (ready_sound ok)
  simpa only [add_zero,mul_zero,sub_zero] using sweep_sound last

end TwoColours.Zero
