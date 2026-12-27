module

public import ClockMesh

@[expose] public section

/-! Read the functions directly from a mesh. Outside its half-open
intervals proposals are zero. Above E the price is zero as well. -/
open Set
noncomputable section
namespace TwoColours.Cells.Mesh
open Reduced

variable (t : Mesh)
def hit (v : ℝ) (i : ℕ) := i < t.count ∧ v ∈ Ico (t.x i).val (t.x (i+1)).val

open Classical in
def value (f : TransferCell → ℝ) (d v : ℝ) :=
  if h : ∃ i, t.hit v i then f (t.cells h.choose) else d

def price (d : Fr) (v : ℝ) := if v < t.w.E.val then t.value (fun c => c.band.fee.val) d.val v else 0
def shifts (j : ℕ) (v : ℝ) := t.value (fun c => (c.band.shift j).val) 0 v

variable {t} {v : ℝ} {i : ℕ}

lemma read (ok : t.check = true) (hi : t.hit v i) (f : TransferCell → ℝ) (d : ℝ) :
    t.value f d v = f (t.cells i) := by
  have h : ∃ j, t.hit v j := ⟨i,hi⟩
  have hj := h.choose_spec
  have mono := t.ordered ok
  have eq : h.choose = i := by
    rcases lt_trichotomy h.choose i with a|a|a
    · exact (not_lt.mpr ((mono a).trans hi.2.1) hj.2.2).elim
    · exact a
    · exact (not_lt.mpr ((mono a).trans hj.2.1) hi.2.2).elim
  rw [value,dite_eq_left h,eq]

theorem fees (ok : t.check = true) (d : Fr) : t.Fees (t.price d) t.shifts := by
  constructor
  · intro i hi v hv
    unfold price
    split
    · exact (read ok ⟨hi,hv⟩ _ _).le
    · exact Fr.nn _
  · intro i hi v hv j
    exact read ok ⟨hi,hv⟩ _ _

theorem nn (d : Fr) (v : ℝ) : 0 ≤ t.price d v := by
  unfold price value
  split
  · split <;> exact Fr.nn _
  · exact le_rfl

theorem stop (d : Fr) (hv : t.w.E.val ≤ v) : t.price d v = 0 := by
  rw [price,ite_eq_right (not_lt.mpr hv)]

def bounded (t : Mesh) := (List.range t.count).all fun i =>
  ((t.cells i).band.shift 2).le (Fr.nat 1)

theorem proposals (ok : t.bounded = true)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0) :
    Proposals t.shifts := by
  simp only [bounded,List.all_eq_true,List.mem_range,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  constructor
  · intro j p _
    unfold shifts value
    split
    · exact Fr.nn _
    · exact le_rfl
  · intro p _
    unfold shifts value
    split
    next h => exact ok _ h.choose_spec.1
    · exact zero_le_one
  · intro j hj p _
    unfold shifts value
    split
    next h => simp only [high _ h.choose_spec.1 j hj,Fr.vnat,Nat.cast_zero]
    · rfl

theorem realize {r : ℕ} (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true) (d : Fr) :
    ∃ k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val,
      t.Valid k.clock (t.price d) k.strip.dh k.strip.m t.shifts :=
  t.sound hl hu (fees ok d) ok

end TwoColours.Cells.Mesh
