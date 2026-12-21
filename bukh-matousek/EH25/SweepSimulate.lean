module

public import EH25.SweepFuture

@[expose] public section

/-! Simulation of one sweep with preliminary thinning before each
commitment and explicit filler turns, including all discarded blocks. -/
namespace EH25.SweepOnline
variable {S X B C : Type} {d : Nat}

abbrev Turn (S X B : Type) := (S × X) × Option B
abbrev Entry (S X C B : Type) (d : Nat) := Row (S × X) (Track C d) B

def block (a : Entry S X C B d) := a.1.key.2
def actual (a : Entry S X C B d) : Turn S X B := (a.1.key,some a.2)

/-- S can contain the whole past play. X is a current block with its
old data. A letter specifies the record to play, none means fillers. -/
structure Step (S X B C : Type) where
  advance : S → X → Option B → S
  signs : S × X → List (S × X) → List X → C

namespace Step
variable (g : Step S X B C)

/-- A full play including the blocks discarded by future thinning. -/
def Played : S → List X → List (Turn S X B) → Prop
  | _, [], turns => turns = []
  | _, _::_, [] => False
  | s, x::xs, ((t,y),b)::rest => s = t ∧ x = y ∧ Played (g.advance s x b) xs rest

theorem fill (s : S) (xs : List X) : ∃ turns, g.Played s xs turns := by
  induction xs generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ts,h⟩ := ih (g.advance s x none)
    exact ⟨((s,x),none)::ts,rfl,rfl,h⟩

def Accurate : List (S × X) → List (Entry S X C B d) → Prop
  | _, [] => True
  | past, a::xs =>
    (∀ ps : List (S × X), ps.Sublist past → ∀ fs : List X, fs.Sublist (xs.map block) →
      ∀ j : Fin (d+1), fs.length = j.val → a.1.color ps j = g.signs a.1.key ps fs) ∧
    Accurate (past ++ [a.1.key]) xs

end Step

/-- Number of blocks needed with m committed rounds and n still to go. -/
def supply (r d : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, n+1 => preliminary r d (supply r d (m+1) n) (2^m) + 1
termination_by _ n => n

namespace Step
variable (g : Step S X B C)

theorem simulate [Inhabited C] (palette : List C) (full : ∀ c, c ∈ palette)
    (act : Strategy (S × X) (Track C d) B)
    (history : List (Obs (S × X) (Track C d))) (s : S) (xs pool : List X)
    (sub : pool.Sublist xs) (n : Nat)
    (enough : supply palette.length d history.length n ≤ pool.length) :
    ∃ (ys : List (Entry S X C B d)) (turns : List (Turn S X B)),
      Plays act history ys ∧ ys.length = n ∧ (ys.map block).Sublist pool ∧
      g.Played s xs turns ∧ (ys.map actual).Sublist turns ∧ g.Accurate (history.map Obs.key) ys := by
  induction xs generalizing history s pool n with
  | nil =>
    have emp : pool = [] := by simpa using sub
    cases n with
    | zero => exact ⟨[],[],trivial,rfl,List.nil_sublist _,rfl,List.nil_sublist _,trivial⟩
    | succ n => simp [emp,supply] at enough
  | cons x xs ih =>
    cases n with
    | zero =>
      obtain ⟨ts,h⟩ := g.fill s (x::xs)
      exact ⟨[],ts,trivial,rfl,List.nil_sublist _,h,List.nil_sublist _,trivial⟩
    | succ n =>
      rcases List.sublist_cons_iff.mp sub with tail | ⟨zs,rfl,tail⟩
      · obtain ⟨ys,ts,play,len,keep,run,proj,accurate⟩ :=
          ih history (g.advance s x none) pool tail (n+1) enough
        exact ⟨ys,((s,x),none)::ts,play,len,keep,⟨rfl,rfl,run⟩,proj.cons _,accurate⟩
      · rw [supply,List.length_cons,Nat.succ_le_succ_iff] at enough
        let k := supply palette.length d (history.length+1) n
        obtain ⟨us,report,thin,len,correct⟩ :=
          future palette full d k (history.map Obs.key) (g.signs (s,x)) zs
            (by simpa only [List.length_map,k] using enough)
        let ob : Obs (S × X) (Track C d) := ⟨(s,x),report⟩
        let b := act history ob
        let a : Entry S X C B d := (ob,b)
        obtain ⟨ys,ts,play,ly,keep,run,proj,accurate⟩ :=
          ih (history ++ [ob]) (g.advance s x (some b)) us (thin.trans tail) n
            (by simpa [k] using len)
        refine ⟨a::ys,((s,x),some b)::ts,⟨rfl,play⟩,by simp [ly],
          (keep.trans thin).cons_cons _,⟨rfl,rfl,run⟩,proj.cons_cons _,?_,?_⟩
        · exact fun ps sp fs sf j => correct ps sp fs (sf.trans keep) j
        · simpa only [List.map_append,List.map_cons,List.map_nil] using accurate

end Step
end EH25.SweepOnline
