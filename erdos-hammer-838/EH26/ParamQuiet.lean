module

public import EH26.LawsSampling
public import EH26.ParamCauchy

/-! Close the previous-cell noise budget from a single squared
total-variation estimate on the empirical joint law. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core Erdos838.Extraction EH25.Geo Laws

variable {X : Type} {k d : Nat} (s : Laws.Source X k d) (w : s.Sample)

def mass := (w.xs.length:Rat)*size s.F.q (sampleSize d)
def charge := distance w.xs (s.family w (sampleSize d)).flatten d

def Cauchy (B C : Nat) :=
  (charge s w)^2*(s.F.q:Rat)^4 ≤ (mass s w)^2*(cost B C d:Rat)

theorem selected_length (h : Nat) :
    (s.family w h).flatten.length ≤ size s.F.q h * s.times.length := by
  unfold Laws.Source.family Laws.size
  generalize selections s.F.q h = as
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_*_)]
    apply Nat.add_le_add _ ih
    rw [Laws.Source.listing,List.length_map]
    exact List.length_filter_le ..

theorem quiet {B C : Nat} {D : Nat → X → Rat} (cal : s.Calibrated D)
    (pd : 0 < d) (long : s.times.length ≤ d^3)
    (small : ∀ i ∈ s.times, ∀ x, Occurs s.L x → s.cell i x < d^2)
    (room : (40*Cells.Grid.logL d)^2 * cost B C d ≤ s.F.q^4)
    (tv : Cauchy s w B C) : s.Quiet w D (sampleSize d) := by
  have p : 0 ≤ mass s w := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have v := cauchy s.F.many p room tv
  rw [Laws.Source.Quiet,← s.family_noise w cal]
  refine one_bit _ _ pd
    (Nat.le_trans (selected_length s w _) (Nat.mul_le_mul_left _ long)) ?_ v
  intro e he x hx
  obtain ⟨es,h,m⟩ := List.mem_flatten.mp he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact small i (List.mem_filter.mp hi).1 _ (w.support _ hx).1

end EH26.Param
