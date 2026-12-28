module

public import LocalRows

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr Finset
namespace AllColours.Bounded.Program
variable (A : Program) {r : ℕ} {a b d w : ℝ} (P : Data r a b d w) (M : Mesh)

def short : Bool :=
  A.grid.check && A.grid.guard A.f && decide (12 ≤ A.bands.l) &&
  A.bands.many A.E A.L &&
  (List.range 11).all (fun i => A.bands.test (i+1) (A.early i) (A.late i)) &&
  A.bands.small (A.early 11) (A.late 11) &&
  ((A.total 12).add ((A.early 11).add (A.late 11))).le (nat 1)

theorem short_sound (hr : 34 ≤ r) (hr' : r ≤ 1023) (hd : a-b/r ≤ d) (hw : r*w ≤ 2*b)
    (boxes : A.Encloses P M) (ok : A.short) : UnequalScalar r a b := by
  simp only [short,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨hg,hf⟩,hl⟩,hm⟩,rows⟩,hs⟩,sum⟩ := ok
  have ht : a+w ≤ 3/4 := by
    have hr0 : (34:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [P.sum,P.wp,P.toSplit.top]
  have tail := P.middle_tail hr hr' hd hw
  have many := Bands.many_ok hr ht tail boxes.bands hm
  have loc := P.local_boxes _ A.grid M hr hg hf boxes.cells
  let cap (i : ℕ) := (A.early i).val+(A.late i).val
  let cost (i : ℕ) := if i < 11 then cap i else cap 11*decay (i-11)
  apply P.entropy_join A.grid M hg loc many cost
  · intro i hi
    unfold cost
    split
    next h => exact Bands.row boxes.bands (by omega : 0 < i+1) (by omega) (rows i h)
    next h =>
      rw [show i+1 = 12+(i-11) by omega]
      exact Bands.small_row boxes.bands hs tail _ (by omega)
  · have head : ∑ i ∈ range 11, cost i = ∑ i ∈ range 11, cap i :=
      sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
    have rest (n : ℕ) : ∑ i ∈ range n, cost (11+i) ≤ cap 11*2 := by
      have h : ∑ i ∈ range n, cost (11+i) = cap 11 * ∑ i ∈ range n, decay i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp [cost]
      rw [h]
      exact mul_le_mul_of_nonneg_left (decay_sum _) (add_nonneg (Fr.nn _) (Fr.nn _))
    rw [show r-1-1 = 11+(r-13) by omega,sum_range_add,head]
    rw [vle,vadd,total,vadd,A.total_eq,vadd,vnat,Nat.cast_one] at sum
    unfold cap at *
    linarith only [rest (r-13),sum]

end AllColours.Bounded.Program
namespace AllColours.Bounded.Certificate

def short (C : Certificate) := C.test Program.short

theorem short_sound {C : Certificate} {r : ℕ} {a b : ℝ} (ok : C.short) (hr : 34 ≤ r) (hu : r ≤ 1023)
    (s : Large.Split a b) (rank : C.block.l ≤ r ∧ r ≤ C.block.h)
    (odds : C.block.t.Has (a/b)) : UnequalScalar r a b :=
  of_test (accept := Program.short) (fun D {_ _ _ _ _} P M => D.short_sound P M) ok hr hu s rank odds

end AllColours.Bounded.Certificate
