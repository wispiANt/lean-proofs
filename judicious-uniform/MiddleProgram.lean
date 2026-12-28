module

public import ManyScan

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

/-- Numerical part of an entropy block. Trial counts l,h in bands
are rank minus one. Row index i here pays for binomial index i+1. -/
structure Program where
  grid : Grid
  f : ℕ
  bands : Bands
  early : ℕ → Fr
  late : ℕ → Fr
  E : Fr
  L : Fr

namespace Program
variable (A : Program)

def total : ℕ → Fr
  | 0 => (nat A.grid.cap).div (nat A.grid.q)
  | i+1 => (total i).add ((A.early i).add (A.late i))

def check : Bool :=
  A.grid.check && A.grid.guard A.f && decide (28 ≤ A.bands.l) &&
  A.bands.many A.E A.L &&
  (List.range 27).all (fun i => A.bands.test (i+1) (A.early i) (A.late i)) &&
  (A.total 27).le ((nat 99997).div (nat 100000))

lemma total_eq (n : ℕ) : (A.total n).val =
    A.grid.limit + ∑ i ∈ Finset.range n, ((A.early i).val + (A.late i).val) := by
  induction n with
  | zero => simp [total,Grid.limit]
  | succ n ih => rw [total,Finset.sum_range_succ,vadd,vadd,ih,add_assoc]

variable {r : ℕ} {a b d w : ℝ} (P : Data r a b d w) (M : Mesh)

structure Encloses : Prop where
  cells : P.MeshBoxes (Large.price P.clock) A.grid M A.f
  bands : A.bands.Covers P (Large.price P.clock)

theorem sound (hr : 34 ≤ r) (hr' : r ≤ 1023) (hd : a-b/r ≤ d) (hw : r*w ≤ 2*b)
    (boxes : A.Encloses P M) (ok : A.check) : UnequalScalar r a b := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨hg,hf⟩,hl⟩,hm⟩,rows⟩,sum⟩ := ok
  have ht : a+w ≤ 3/4 := by
    have hr0 : (34:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [P.sum,P.wp,P.toSplit.top]
  have tail := P.middle_tail hr hr' hd hw
  have many := Bands.many_ok hr ht tail boxes.bands hm
  have loc := P.local_boxes _ A.grid M hr hg hf boxes.cells
  apply P.entropy28 (by omega) hg loc many tail (fun i => (A.early i).val+(A.late i).val)
  · intro i hi
    exact Bands.row boxes.bands (by omega : 0 < i+1) (by omega) (rows i hi)
  simpa only [vle,total_eq,vdiv,vnat,Nat.cast_ofNat] using sum

end Program
end AllColours.Bounded
