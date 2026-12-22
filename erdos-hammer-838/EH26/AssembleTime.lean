module

public import EH26.AssembleOrder
public import EH26.TranslateLocal

/-! A finite linear chronology admits consecutive time stamps. No event
is needed as a dummy when the family or the length is zero. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes
variable {u : Family} {n : Nat} {r : Board u}

structure Timeline (r : Board u) (n : Nat) where
  xs : List (Visit u)
  time : Visit u → Nat
  atTime : ∀ x, x.1 < n → xs[time x]? = some x
  cover : ∀ i x, xs[i]? = some x → x.1 < n ∧ time x = i
  lt : ∀ x y, x.1 < n → y.1 < n → (rawRel r.chron x y ↔ time x < time y)

theorem timeline (h : Orders (precedence u) n r) : Nonempty (Timeline r n) := by
  obtain ⟨xs,s,o⟩ := listing_of_linear (nodes u) all_nodes h.chron
  have ex (x : Visit u) : ∃ i : Nat, x.1 < n → xs[i]? = some x := by
    by_cases hx : x.1 < n
    · obtain ⟨i,b,e⟩ := List.mem_iff_getElem.mp ((o x).mpr hx)
      exact ⟨i,fun _ => by rw [List.getElem?_eq_getElem b,e]⟩
    · exact ⟨0,fun p => False.elim (hx p)⟩
  let time := fun x => (ex x).choose
  have ev (x) (hx : x.1 < n) : xs[time x]? = some x := (ex x).choose_spec hx
  have ord {i j : Nat} {x y} (a : xs[i]? = some x) (b : xs[j]? = some y) (p : i < j) :
      rawRel r.chron x y := by
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
    exact List.pairwise_iff_getElem.mp s i j hi hj p
  refine ⟨xs,time,ev,?_,?_⟩
  · intro i x e
    have hx := (o x).mp (List.mem_of_getElem? e)
    refine ⟨hx,?_⟩
    rcases Nat.lt_trichotomy (time x) i with p|p|p
    · exact False.elim (h.chron.irrefl _ hx (ord (ev _ hx) e p))
    · exact p
    · exact False.elim (h.chron.irrefl _ hx (ord e (ev _ hx) p))
  · intro x y hx hy
    refine ⟨?_,ord (ev _ hx) (ev _ hy)⟩
    intro a
    rcases Nat.lt_trichotomy (time x) (time y) with p|p|p
    · exact p
    · have e := ev _ hx
      rw [p,ev _ hy] at e
      cases Option.some.inj e
      exact False.elim (h.chron.irrefl _ hx a)
    · exact False.elim (h.chron.irrefl _ hx
        (h.chron.trans _ _ _ hx hy hx a (ord (ev _ hy) (ev _ hx) p)))

namespace Timeline
variable (d : Timeline r n)

def level (t : Nat) :=
  match d.xs[t]? with
  | some x => height (r.label x.1) x.2
  | none => 0

theorem anti (h : Orders (precedence u) n r) (s t : Nat) (le : s ≤ t) (b : t < d.xs.length) :
    d.level t ≤ d.level s := by
  have a := List.getElem?_eq_getElem (Nat.lt_of_le_of_lt le b)
  have c := List.getElem?_eq_getElem b
  obtain ⟨hx,ex⟩ := d.cover _ _ a
  obtain ⟨hy,ey⟩ := d.cover _ _ c
  rw [level,level,a,c]
  apply Nat.le_of_not_lt
  intro p
  have q := (d.lt _ _ hy hx).mp (h.force _ _ hy hx (decide_eq_true (Or.inl p)))
  omega

def tick (x : Place u) (i : Fin (width u)) := d.time (x.1,x.2,i)

theorem inc (h : Orders (precedence u) n r) (x : Place u) (hx : x.1 < n)
    (i j : Fin (width u)) (p : i.val < j.val) : d.tick x i < d.tick x j := by
  apply (d.lt _ _ hx hx).mp
  apply h.force _ _ hx hx
  exact decide_eq_true (Or.inr ⟨by simp,rfl,p⟩)

theorem tick_level (x : Place u) (hx : x.1 < n) (i : Fin (width u))
    (b : i.val < (r.label x.1 x.2).stop) :
    d.level (d.tick x i) = (r.label x.1 x.2).level i.val := by
  rw [level,tick,d.atTime _ hx]
  exact if_pos b

theorem in_range (x : Place u) (hx : x.1 < n) (i : Fin (width u)) :
    d.tick x i < d.xs.length :=
  (List.getElem?_eq_some_iff.mp (d.atTime (x.1,x.2,i) hx)).choose

end Timeline
end EH26.Geo.Words.Game.Translate
