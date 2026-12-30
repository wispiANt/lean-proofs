module

public import Spanning.Separation

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
  {a b c : Fin n}

/-- Outside the separator every predecessor of a source-side vertex stays on that side. -/
private theorem stays (t : Tournament T) (cut : Sep T s X) (ha : a ∉ s)
    (xa : X a) (hb : b ∉ s) (ba : T b a) : X b :=
  Classical.byContradiction fun nb => t.2 b a ba (cut a b ha hb xa nb)

theorem side_previous (t : Tournament T) (deg : ∀ v, k ≤ indeg T v)
    (hs : s.length < k) (cut : Sep T s X) (ha : a ∉ s) (xa : X a) :
    ∃ b, b ∉ s ∧ X b ∧ T b a := by
  apply Classical.byContradiction
  intro bad
  let P := (List.finRange n).filter (fun v => decide (T v a))
  have nd : P.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : P ⊆ s := by
    intro v hv
    have e : T v a := of_decide_eq_true (List.mem_filter.mp hv).2
    exact Classical.byContradiction fun h => bad ⟨v,h,stays t cut ha xa h e,e⟩
  have low := deg a
  rw [indeg_eq_filter] at low
  exact Nat.not_le_of_lt hs (Nat.le_trans low (nd.length_le_of_subset sub))

/-- Starting at any survivor, two predecessor steps give three distinct members. -/
theorem side_three (t : Tournament T) (deg : ∀ v, k ≤ indeg T v)
    (hs : s.length < k) (cut : Sep T s X) (ha : a ∉ s) (xa : X a) :
    ∃ b c, [a,b,c].Nodup ∧ b ∉ s ∧ X b ∧ c ∉ s ∧ X c := by
  obtain ⟨b,hb,xb,ba⟩ := side_previous t deg hs cut ha xa
  obtain ⟨c,hc,xc,cb⟩ := side_previous t deg hs cut hb xb
  have ab : a ≠ b := fun e => t.1.1 b (e ▸ ba)
  have bc : b ≠ c := fun e => t.1.1 c (e ▸ cb)
  have ac : a ≠ c := fun e => t.2 b a ba (e.symm ▸ cb)
  exact ⟨b,c,by simp [ab,bc,ac],hb,xb,hc,xc⟩

/-- A sole possible predecessor p outside s forces equality in the degree bound. -/
private theorem saturated {v p : Fin n} (low : 4 ≤ indeg T v) (hs : s.length < 4)
    (only : ∀ u, u ∉ s → T u v → u = p) :
    s.length = 3 ∧ indeg T v = 4 ∧ ∀ z ∈ s, T z v := by
  let P := (List.finRange n).filter (fun u => decide (T u v))
  have mem (u) : u ∈ P ↔ T u v := by simp [P,List.mem_finRange]
  have nd : P.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sub : P ⊆ p :: s := by
    intro u hu
    by_cases h : u ∈ s
    · exact List.mem_cons.mpr (.inr h)
    · exact List.mem_cons.mpr (.inl (only u h ((mem u).mp hu)))
  have len : indeg T v = P.length := indeg_eq_filter T v
  have hi := nd.length_le_of_subset sub
  rw [List.length_cons] at hi
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  apply Classical.byContradiction
  intro miss
  have nd' : (z :: P).Nodup := List.nodup_cons.mpr ⟨fun f => miss ((mem z).mp f),nd⟩
  have sub' : z :: P ⊆ p :: s := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|e
    · exact List.mem_cons.mpr (.inr hz)
    · exact sub e
  have := nd'.length_le_of_subset sub'
  simp only [List.length_cons] at this
  omega

/-- A source side of order three must be cyclic and receive every separator arc. -/
theorem triangle_structure (t : Tournament T) (deg : ∀ v, 4 ≤ indeg T v)
    (hs : s.length < 4) (cut : Sep T s X) (nd : [a,b,c].Nodup)
    (side : ∀ v, v ∈ [a,b,c] ↔ v ∉ s ∧ X v) :
    s.length = 3 ∧ (∀ z ∈ s, ∀ v ∈ [a,b,c], T z v) ∧
    (∀ v ∈ [a,b,c], indeg T v = 4) ∧
    ((T a b ∧ T b c ∧ T c a) ∨ (T a c ∧ T c b ∧ T b a)) := by
  have incoming (v) (hv : v ∈ [a,b,c]) : ∃ u, u ∈ [a,b,c] ∧ T u v := by
    obtain ⟨h,x⟩ := (side v).mp hv
    obtain ⟨u,hu,xu,e⟩ := side_previous t deg hs cut h x
    exact ⟨u,(side u).mpr ⟨hu,xu⟩,e⟩
  have loop := t.1.1
  have asym := t.2
  have cycle : (T a b ∧ T b c ∧ T c a) ∨ (T a c ∧ T c b ∧ T b a) := by
    obtain ⟨i,hi,ia⟩ := incoming a (by simp)
    obtain ⟨j,hj,jb⟩ := incoming b (by simp)
    obtain ⟨l,hl,lc⟩ := incoming c (by simp)
    simp at hi hj hl
    have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have pair := t.1.2 a b ab
    grind
  have sat (v) (hv : v ∈ [a,b,c]) :
      s.length = 3 ∧ indeg T v = 4 ∧ ∀ z ∈ s, T z v := by
    obtain ⟨p,hp,pv⟩ := incoming v hv
    apply saturated (p := p) (deg v) hs
    intro u hu uv
    obtain ⟨h,x⟩ := (side v).mp hv
    have mem := (side u).mpr ⟨hu,stays t cut h x hu uv⟩
    simp at hv hp mem
    grind
  exact ⟨(sat a (by simp)).1, fun z hz v hv => (sat v hv).2.2 z hz,
    fun v hv => (sat v hv).2.1,cycle⟩

end Spanning
