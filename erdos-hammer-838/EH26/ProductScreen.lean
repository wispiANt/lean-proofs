module

public import EH26.ProductTraces
public import EH26.SpeedBracket

/-! Marker strategies are hereditary and realize every individual
signed alphabet. This also discharges the two screening obligations. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt Erdos838.Geometry RealPlane Erdos838.Extraction.Plane

variable {c : Nat} {A : Nat → Code} {u v : Family}

def restrictRanks (A : Nat → Code) {rs : List Nat} (s : rs.Sublist (List.range c)) :
    Keep c rs.length A (A ∘ atRank rs) where
  to := atRank rs
  bound r hr := by
    rw [atRank_eq hr]
    exact List.mem_range.mp (s.subset (List.getElem_mem hr))
  inc r t rt ht := by
    have hr : r < rs.length := by omega
    rw [atRank_eq hr,atRank_eq ht]
    exact List.pairwise_iff_getElem.mp (List.Pairwise.sublist s List.pairwise_lt_range) r t hr ht rt
  code _ _ := rfl

def solo (r x : Nat) : Word := fun s => if s = r then Code.letter x else none

theorem solo_key (r x : Nat) : key (solo r x) r = x := by simp [solo,key,Code.rank_letter]

theorem solo_spell {r x : Nat} (h : x ≤ (A r).last) : Spells c A (solo r x) := by
  intro s _
  by_cases e : s = r
  · subst s; rw [solo_key]; exact h
  · simp only [key,solo,if_neg e,Code.rank]
    exact Nat.zero_le _

theorem solo_past (T : Time) (r x y : Nat) :
    Past c T (solo r x) (solo r y) (T r (key (solo r x) r) (key (solo r y) r)) := by
  intro s _ ne
  by_cases e : s = r
  · subst s; exact Nat.le_refl _
  · simp [key,solo,e] at ne

theorem Strategy.drawn (g : Strategy c A) (r : Nat) (hr : r < c) :
    Speed.Drawn (A r).last (A r).sign := by
  let ls := List.range ((A r).last+1)
  let p := fun n x => g.pt n (solo r x)
  have le (x : Nat) (hx : x ∈ ls) : x ≤ (A r).last := Nat.le_of_lt_succ (List.mem_range.mp hx)
  have pair : Eventually fun n => ∀ x ∈ ls, ∀ y ∈ ls, x < y → (p n x).x < (p n y).x := by
    apply finite
    intro x hx
    apply finite
    intro y hy
    by_cases h : x < y
    · have a := (g.left (solo_spell (le _ hx)) (solo_spell (le _ hy)) hr
        (by rw [solo_key,solo_key]; exact h) (solo_past _ _ _ _)).1
      exact a.strict.mono (fun n t _ => by unfold p Strategy.pt; grind)
    · exact ⟨0,fun _ _ ne => False.elim (h ne)⟩
  have triple : Eventually fun n => ∀ x ∈ ls, ∀ y ∈ ls, ∀ z ∈ ls, x < y → y < z →
      0 < signed (dir ((A r).sign x y z)) (p n x) (p n y) (p n z) := by
    apply finite
    intro x hx
    apply finite
    intro y hy
    apply finite
    intro z hz
    by_cases h : x < y ∧ y < z
    · have a := g.turn (solo_spell (le _ hx)) (solo_spell (le _ hy)) (solo_spell (le _ hz)) hr
        (by rw [solo_key,solo_key]; exact h.1) (by rw [solo_key,solo_key]; exact h.2)
        (solo_past _ _ _ _) (solo_past _ _ _ _)
      rw [solo_key,solo_key,solo_key] at a
      exact a.strict.mono fun _ t _ _ => t
    · exact ⟨0,fun _ _ a b => False.elim (h ⟨a,b⟩)⟩
  obtain ⟨n,a,b⟩ := (pair.and triple).some
  have mem (x) (h : x ≤ (A r).last) : x ∈ ls := List.mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨p n,fun x y xy hy => a _ (mem x (by omega)) _ (mem y hy) xy,?_⟩
  intro x y z xy yz hz
  have mx := mem x (by omega)
  have my := mem y (by omega)
  have mz := mem z hz
  have h := (turn_iff (a _ mx _ my xy) (a _ my _ mz yz) _).mpr (b _ mx _ my _ mz xy yz)
  cases e : (A r).sign x y z <;> simpa only [e,dir,if_true,Bool.false_eq_true,if_false,Turns] using h

theorem Markers.drawn (m : Markers u) {a : Code} (ha : a ∈ u.types) :
    Speed.Drawn a.last a.sign := by
  obtain ⟨c,A,t,⟨g⟩⟩ := m 1 (by decide)
  have l : a ∈ (List.range c).map A := t.symm.subset (by simpa)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp l
  exact g.drawn _ (List.mem_range.mp hr)

theorem localSigns : Speed.LocalSigns Markers :=
  Speed.of_drawn (fun _ _ _ _ m _ h => m.drawn h)

end EH26.Geo.Words
