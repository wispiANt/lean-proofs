module

public import EH25.SweepRamsey
public import EH25.SweepCodes

@[expose] public section

/-! Deterministic finite alternative to the probabilistic step in SWEEPS.
Each singleton color runs an isolated copy of the strategy. Its first hit
spells the first letter. Later hits use two simultaneous tracks, without
and with that first hit as an extra initial role. -/
namespace EH25.SweepOnline
open SweepCodes SweepRamsey

structure Obs (X C : Type) where
  key : X
  color : List X → C

abbrev Row (X C B : Type) := Obs X C × B
abbrev Strategy (X C B : Type) := List (Obs X C) → Obs X C → B
variable {X C B : Type}

def key (a : Row X C B) : X := a.1.key

/-- Only past and current observations are available to the player. -/
def Plays (s : Strategy X C B) : List (Obs X C) → List (Row X C B) → Prop
  | _, [] => True
  | hist, a::xs => a.2 = s hist a.1 ∧ Plays s (hist ++ [a.1]) xs

/-- Equality on tuples sharing their proper prefix of positions. -/
def Stable (xs : List (Row X C B)) : Prop :=
  ∀ (ps : List (Row X C B)) a b, (ps ++ [a,b]).Sublist xs →
    a.1.color (ps.map key) = b.1.color (ps.map key)

def grow (x : X) (a : Obs X C) : Obs X (C × C) :=
  ⟨a.key,fun ps => (a.color ps,a.color (x::ps))⟩

def growRow (x : X) (a : Row X C B) : Row X (C × C) B := (grow x a.1,a.2)

theorem stable_cons (x : Row X C B) (xs : List (Row X C B))
    (same : ∀ a ∈ xs, a.1.color [] = x.1.color [])
    (h : Stable (xs.map (growRow x.1.key))) : Stable (x::xs) := by
  have both (ps : List (Row X C B)) (a b : Row X C B) (sub : (ps ++ [a,b]).Sublist xs) :
      (a.1.color (ps.map key),a.1.color (x.1.key :: ps.map key)) =
      (b.1.color (ps.map key),b.1.color (x.1.key :: ps.map key)) := by
    have p := sub.map (growRow x.1.key)
    rw [List.map_append,List.map_cons,List.map_cons,List.map_nil] at p
    have eq := h _ _ _ p
    rw [List.map_map] at eq
    exact eq
  intro ps a b sub
  rcases List.sublist_cons_iff.mp sub with s | ⟨r,eq,s⟩
  · exact congrArg Prod.fst (both ps a b s)
  · cases ps with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact (same b (List.mem_of_cons_sublist s)).symm
    | cons z ps =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact congrArg Prod.snd (both ps a b s)

def isolate [DecidableEq C] (s : Strategy X C B) : Strategy X C B :=
  fun history x => s (history.filter (fun a => decide (a.color [] = x.color []))) x

theorem isolated [DecidableEq C] (s : Strategy X C B) (c : C)
    (hist : List (Obs X C)) (xs : List (Row X C B)) (p : Plays (isolate s) hist xs) :
    Plays s (hist.filter (fun a => decide (a.color [] = c)))
      (xs.filter (fun a => decide (a.1.color [] = c))) := by
  induction xs generalizing hist with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨act,rest⟩ := p
    have tail := ih _ rest
    by_cases e : x.1.color [] = c
    · simp only [List.filter_cons,e,decide_true,ite_true,Plays]
      exact ⟨by simpa [isolate,e] using act, by simpa [e] using tail⟩
    · simpa [e] using tail

def beginWith (b : B) (s : Strategy X (C × C) B) : Strategy X C B
  | [], _ => b
  | x::xs, a => s (xs.map (grow x.key)) (grow x.key a)

theorem grow_plays (b : B) (s : Strategy X (C × C) B)
    (x : Obs X C) (hist : List (Obs X C)) (xs : List (Row X C B))
    (p : Plays (beginWith b s) (x::hist) xs) :
    Plays s (hist.map (grow x.key)) (xs.map (growRow x.key)) := by
  induction xs generalizing hist with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨act,rest⟩ := p
    exact ⟨act,by simpa [growRow] using ih (hist ++ [y.1]) rest⟩

def horizon (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => r * horizon (r*r) k + 1

theorem fan_strategy [Inhabited B] (X : Type) (w : List B) (palette : List C)
    (full : ∀ c, c ∈ palette) :
    ∃ s : Strategy X C B, ∀ xs, Plays s [] xs → horizon palette.length w.length ≤ xs.length →
      ∃ ys : List (Row X C B), ys.Sublist xs ∧ ys.map Prod.snd = w ∧ Stable ys := by
  classical
  induction w generalizing C with
  | nil =>
    refine ⟨fun _ _ => default,fun _ _ _ => ⟨[],List.nil_sublist _,rfl,?_⟩⟩
    intro ps a b p
    simp at p
  | cons b w ih =>
    obtain ⟨s,hs⟩ := ih (product palette palette) (fun q => prod_mem (full q.1) (full q.2))
    refine ⟨isolate (beginWith b s),?_⟩
    intro xs play size
    have len : (product palette palette).length = palette.length * palette.length := by
      have aux (m : List C) : (product m palette).length = m.length * palette.length := by
        induction m with
        | nil => simp [product]
        | cons a m h =>
          unfold product at *
          simp [h,Nat.add_mul,Nat.add_comm]
      exact aux palette
    rw [List.length_cons,horizon,← len] at size
    obtain ⟨c,_,long⟩ := many palette (fun a : Row X C B => a.1.color []) xs
      (fun _ _ => full _) (horizon (product palette palette).length w.length) size
    have sub := List.filter_sublist (l := xs) (p := fun a => decide (a.1.color [] = c))
    have follow := isolated _ c _ _ play
    let ys := xs.filter (fun a => decide (a.1.color [] = c))
    have colors : ∀ y ∈ ys, y.1.color [] = c :=
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    change Plays _ [] ys at follow
    change ys.Sublist xs at sub
    change _ < ys.length at long
    generalize ys = zs at long sub follow colors
    cases zs with
    | nil => simp at long
    | cons x zs =>
      obtain ⟨first,rest⟩ := follow
      have playTail := grow_plays b s x.1 [] zs rest
      obtain ⟨out,so,letters,stable⟩ := hs _ playTail (by simp only [List.length_map,List.length_cons] at *; omega)
      obtain ⟨tail,st,rfl⟩ := List.sublist_map_iff.mp so
      refine ⟨x::tail,(st.cons_cons _).trans sub,?_,stable_cons x tail ?_ stable⟩
      · rw [List.map_map] at letters
        change x.2 = b at first
        change tail.map Prod.snd = w at letters
        simp only [List.map_cons,first,letters]
      · intro y hy
        exact (colors y (List.mem_cons_of_mem _ (st.subset hy))).trans
          (colors x (by simp)).symm

end EH25.SweepOnline
