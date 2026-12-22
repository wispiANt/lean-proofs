module

public import EH26.DenseTransfer

/-! Single-tree tests on the actual pruned census. The charge is taken
under the full new tree law. The tests are evaluated before making
any whole-tree discard. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Layout
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source Laws.Source.Cohort
open EH25.Opt (cap)
open Cells.Grid Geo.Words.Game.Marker
open scoped Classical

variable {X P : Type} {k d K G Z W : Nat} {s : Laws.Source X k d}
    {hz : 0 < Z} {l : Tape X k d K ((k-1)*Z)} {ρ : Rat} (L : Layout s P G hz l)
    (w : s.Sample) (bad : Grid X → Bool) (p : 0 < ρ)

abbrev first := L.A.screen w bad l p

abbrev trees {s : Laws.Source X k d} (w : s.Sample) := (s.tree w (s.mixed w) true).trees

def witness (f : ∀ z : s.Cohort w, ∀ i, z.u.T i → Prop) (T : Law (Grid X)) :=
  decide (∃ z : s.Cohort w, ∃ i, ∃ t, z.tree i t = T ∧
    0 < (alive (L.first w bad p) T (z.rows i t)).length ∧ f z i t)

def line := L.witness w bad p fun z i t =>
  ¬ (L.table z i (L.first w bad p) t).Clear (L.block z i (L.first w bad p) t)

def varies := L.witness w bad p fun z i t =>
  ¬ L.Passive z i (L.first w bad p) t

def deficit := (edge s w (L.first w bad p) hz).failure s.F

def reject (T : Law (Grid X)) :=
  L.line w bad p T || L.varies w bad p T || L.deficit w bad p T

def checks
    (a : (L.A.tests w bad).budget ≤ Param.trunc (cap k) s.F.q d + (W:Rat)/logL d)
    (b : charge (trees w) (L.reject w bad p) ≤ (W:Rat)/logL d +
      (W:Rat)*(vectors (cap k) d*Geo.Words.Game.Marker.precision (scale K (cap k) ((k-1)*Z) d))) :
    s.Checks w K ((k-1)*Z) W where
  path := L.A.tests w bad
  single := test_valid _ _
  budget := a
  discard := exactTest (trees w) (L.reject w bad p)
  failures := test_valid _ _
  small := by rw [exact_budget]; exact b

theorem accept (c : s.Checks w K ((k-1)*Z) W)
    (del : c.path = L.A.tests w bad)
    (test : c.discard = exactTest (trees w) (L.reject w bad p))
    (z : s.Cohort w) (i : s.Class w) (h : z.Setup G ((k-1)*Z) ρ) :
    L.Clean i h c := by
  let q := h.cut l c
  let r := L.first w bad p
  have er : q.erase = r.erase := by
    funext x
    change (_ || (c.path.labels.any fun j => c.path.bad j x)) = _
    rw [del]
    rfl
  have accepted (t : z.u.T i) (ht : kept i h l c t) :
      (L.table z i q t).Clear (L.block z i q t) ∧ L.Passive z i q t ∧
      (edge s w q hz).failure s.F (z.tree i t) = false := by
    have b : q.reject (z.tree i t) = false := (retained i h c ht (Nat.zero_le _)).2
    have a : r.reject (z.tree i t) = false := rfl
    have n : 0 < (alive r (z.tree i t) (z.rows i t)).length := by
      have m : 0 < (alive q (z.tree i t) (z.rows i t)).length := of_decide_eq_true ht
      simp only [alive,b,er] at m
      simpa only [alive,a] using m
    have e : L.reject w bad p (z.tree i t) = false := by
      change (c.discard.labels.any fun j => c.discard.bad j (z.tree i t)) = false at b
      simpa only [test,exactTest,List.any_cons,List.any_nil,Bool.or_false] using b
    obtain ⟨u,f⟩ := Bool.or_eq_false_iff.mp e
    obtain ⟨v,g⟩ := Bool.or_eq_false_iff.mp u
    have o := (L.transfer z i t er b a).mpr
      ⟨Classical.byContradiction fun x => (of_decide_eq_false v) ⟨z,i,t,rfl,n,x⟩,
       Classical.byContradiction fun x => (of_decide_eq_false g) ⟨z,i,t,rfl,n,x⟩⟩
    refine ⟨o.1,o.2,?_⟩
    have j : edge s w q hz = edge s w r hz := by rw [edge,edge,er]
    rw [j]
    exact f
  refine ⟨?_,fun t ht => (accepted t ht).1,fun t ht => (accepted t ht).2.1,
    fun t ht => (accepted t ht).2.2⟩
  intro t ht u hu a ha
  have x : q.erase (z.rep i q t u) = false := (retained i h c ht hu).1
  rw [er] at x
  exact L.A.good (L.A.screened w bad l p x).1 ha

end EH26.Dense.Layout
