module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {Y : List (Fin n)}

/-- If all flexible heads have score at most four, there are exactly nine
of them. Their four losses are internal, so they dominate the remaining sink. -/
theorem odd_regular {F : List (Fin n)} (t : Tournament T) (nd : F.Nodup)
    (sub : F ⊆ Y) (len : 9 ≤ F.length) (low : ∀ y ∈ F, entries T Y y ≤ 4) :
    F.length = 9 ∧ ∀ y ∈ F, entries T Y y = 4 ∧
      ∀ z ∈ Y, T z y → z ∈ F := by
  have cap (y) (hy : y ∈ F) : entries T F y ≤ 4 :=
    Nat.le_trans (entries_le T nd sub y) (low y hy)
  obtain ⟨bound,sat⟩ := score_limit t nd cap
  have eq : F.length = 9 := by omega
  refine ⟨eq,?_⟩
  intro y hy
  have full : entries T F y = 4 := sat eq y hy
  have := entries_le T nd sub y
  have := low y hy
  refine ⟨by omega,?_⟩
  intro z zy e
  apply Classical.byContradiction
  intro no
  have fresh : z ∉ F.filter (fun i => decide (T i y)) := fun h => no (List.mem_filter.mp h).1
  have dist := List.nodup_cons.mpr ⟨fresh,nd.filter _⟩
  have incl : z :: (F.filter fun i => decide (T i y)) ⊆ Y.filter (fun i => decide (T i y)) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨zy,decide_eq_true e⟩
    obtain ⟨fi,iy⟩ := List.mem_filter.mp p
    exact List.mem_filter.mpr ⟨sub fi,iy⟩
  have gain : entries T F y + 1 ≤ entries T Y y := dist.length_le_of_subset incl
  omega

/-- Any nonempty group of heads closed under forward arcs contains them
all. Otherwise a missing head has strictly fewer predecessors. -/
theorem odd_spread {F : List (Fin n)} (t : Tournament T) (ny : Y.Nodup)
    (sub : F ⊆ Y) (reg : ∀ y ∈ F, entries T Y y = 4 ∧ ∀ z ∈ Y, T z y → z ∈ F)
    (P : Fin n → Prop) (start : ∃ y ∈ F, P y)
    (step : ∀ y ∈ F, P y → ∀ z ∈ Y, T y z → P z) :
    ∀ z ∈ Y, P z := by
  obtain ⟨y,hy,py⟩ := start
  intro z zy
  apply Classical.byContradiction
  intro miss
  have ne : y ≠ z := fun eq => miss (eq ▸ py)
  have e := (t.1.2 y z ne).resolve_left fun yz => miss (step y hy py z zy yz)
  have hz := (reg y hy).2 z zy e
  have fresh : z ∉ Y.filter (fun i => decide (T i z)) := by simp [t.1.1 z]
  have dist := List.nodup_cons.mpr ⟨fresh,ny.filter _⟩
  have incl : z :: (Y.filter fun i => decide (T i z)) ⊆ Y.filter (fun i => decide (T i y)) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨zy,decide_eq_true e⟩
    obtain ⟨iy,iz⟩ := List.mem_filter.mp p
    have arc := of_decide_eq_true iz
    have fi := (reg z hz).2 i iy arc
    have pi : ¬ P i := fun h => miss (step i fi h z (sub hz) arc)
    have diff : i ≠ y := fun eq => pi (eq.symm ▸ py)
    have edge := (t.1.2 i y diff).resolve_right fun yi => pi (step y hy py i iy yi)
    exact List.mem_filter.mpr ⟨iy,decide_eq_true edge⟩
  have gain : entries T Y z + 1 ≤ entries T Y y := dist.length_le_of_subset incl
  have := (reg y hy).1
  have := (reg z hz).1
  omega

end Spanning
