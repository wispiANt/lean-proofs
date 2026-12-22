module

public import EH26.LawsScript

/-! First splits in a compiled script inherit the strict cell order. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type}

theorem path_mem (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    {x : X} (hx : Occurs (compile ts xs h).path x) : x ∈ xs := by
  induction ts generalizing xs with
  | nil =>
    obtain ⟨_,hw⟩ := hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hw
    cases e
    exact hy
  | cons t ts ih =>
    rw [compile] at hx
    dsimp only at hx
    split at hx
    · split at hx
      · unfold node at hx
        split at hx <;> rw [path,Coin.mix_occurs] at hx <;>
          exact hx.elim (fun u => (List.mem_filter.mp (ih _ _ u)).1)
            (fun u => (List.mem_filter.mp (ih _ _ u)).1)
      · exact (List.mem_filter.mp (ih _ _ hx)).1
    · exact ih _ _ hx

def Divides (ts : List (Test X)) (x y : X) :=
  ∃ pre t rest, ts = pre ++ t::rest ∧ Process.agrees pre x y = true ∧
    t.branch = true ∧ t.take x = true ∧ t.take y = false

theorem divides_cons {t : Test X} {ts : List (Test X)} {x y : X}
    (e : t.take x = t.take y) (s : Divides ts x y) : Divides (t::ts) x y := by
  obtain ⟨a,b,c,rfl,u,v⟩ := s
  exact ⟨t::a,b,c,rfl,by simp [Process.agrees,e] at u ⊢; exact u,v⟩

theorem divides_append {ts us : List (Test X)} {x y : X} (h : Divides (ts++us) x y) :
    Divides ts x y ∨ (Process.agrees ts x y = true ∧ Divides us x y) := by
  obtain ⟨pre,t,rest,e,u,v⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨as,rfl,r⟩|⟨as,rfl,r⟩
  · obtain ⟨p,q⟩ := (agree_append ..).mp u
    exact .inr ⟨p,as,t,rest,r,q,v⟩
  · cases as with
    | nil => simp at r; subst us; exact .inr ⟨by simpa using u,[],t,rest,rfl,rfl,v⟩
    | cons a as =>
      simp at r
      obtain ⟨rfl,rfl⟩ := r
      exact .inl ⟨pre,t,as,rfl,u,v⟩

theorem separated (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (R : X → X → Prop) (safe : ∀ x ∈ xs, ∀ y ∈ xs, Divides ts x y → R x y) :
    (compile ts xs h).AtSplits (Separates R) := by
  induction ts generalizing xs with
  | nil => trivial
  | cons t ts ih =>
    rw [compile]
    have step (p : X → Bool) (u : ∀ x, p x = true → ∀ y, p y = true → t.take x = t.take y)
        (hp : 0 < (xs.filter p).length) :
        (compile ts (xs.filter p) hp).AtSplits (Separates R) := by
      apply ih
      intro x hx y hy e
      obtain ⟨mx,px⟩ := List.mem_filter.mp hx
      obtain ⟨my,py⟩ := List.mem_filter.mp hy
      exact safe x mx y my (divides_cons (u x px y py) e)
    have l := step t.take (by intros; grind)
    have r := step (fun x => !t.take x) (by simp; intros; grind)
    dsimp only
    split
    · rename_i hl
      split
      · rename_i hr
        unfold node
        split
        · rename_i b
          refine ⟨?_,l hl,r hr⟩
          intro x hx y hy
          obtain ⟨mx,px⟩ := List.mem_filter.mp (path_mem _ _ _ hx)
          obtain ⟨my,py⟩ := List.mem_filter.mp (path_mem _ _ _ hy)
          exact safe x mx y my ⟨[],t,ts,rfl,rfl,b,px,by simpa using py⟩
        · exact ⟨l hl,r hr⟩
      · exact l hl
    · rename_i hn
      apply ih
      intro x hx y hy e
      have f (z) (hz : z ∈ xs) : t.take z = false :=
        Bool.eq_false_iff.mpr (fun et => hn (List.length_pos_of_mem
          (List.mem_filter.mpr ⟨hz,et⟩)))
      exact safe x hx y hy (divides_cons ((f x hx).trans (f y hy).symm) e)

theorem ordered {xs : List X} {x y : X} {b : Bool} {a : X → Nat}
    (h : Divides (tests xs b a) x y) : b = true ∧ a x < a y := by
  obtain ⟨pre,t,rest,e,_,v,u,w⟩ := h
  have ht : t ∈ tests xs b a := by simp [e]
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  simp at u w
  exact ⟨v,Nat.lt_of_le_of_lt u w⟩

namespace Script
variable (D : Script X)

theorem separates (R : X → X → Prop)
    (edge : ∀ i ∈ D.times, ∀ x ∈ D.xs, ∀ y ∈ D.xs, D.key i y = D.key i x →
      D.cell i x < D.cell i y → R x y) :
    (compile (D.pre D.times) D.xs D.pos).AtSplits (Separates R) := by
  apply separated
  intro x hx y hy h
  rcases divides_append h with u|⟨_,u⟩
  · exact False.elim (Bool.false_ne_true (ordered u).1)
  suffices ∀ is, is ⊆ D.times → Divides (D.run is) x y → R x y from
    this D.times (fun _ e => e) u
  intro is sub z
  induction is with
  | nil =>
    obtain ⟨pre,t,rest,e,_⟩ := z
    simp [run] at e
  | cons i is ih =>
    rw [run,List.flatMap_cons] at z
    rcases divides_append z with s|⟨_,s⟩
    · rcases divides_append s with a|⟨a,b⟩
      · exact False.elim (Bool.false_ne_true (ordered a).1)
      exact edge i (sub List.mem_cons_self) x hx y hy ((reads _ _ _ hx hy).mp a) (ordered b).2
    · exact ih (fun _ h => sub (List.mem_cons_of_mem i h)) s

end Script
end EH26.Laws
