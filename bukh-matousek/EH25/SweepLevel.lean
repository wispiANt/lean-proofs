module

public import EH25.SweepInvariant

@[expose] public section

/-! One stage in the multi-sweep induction. Consecutive complete blocks
are formed in traversal order, then stored in physical order. -/
namespace EH25.SweepOnline
variable {A Y : Type}

structure Level (A : Type) where
  State : Type
  Letter : Type
  Color : Type
  back : Bool
  d : Nat
  prior : Letter → A
  alphabet : List Letter
  palette : List Color
  dummy : Letter
  padding : Color
  full : ∀ a, a ∈ alphabet
  exhaustive : ∀ c, c ∈ palette

namespace Level
variable (l : Level A)

abbrev Out (Y : Type) := Entry l.State (List Y) l.Color l.Letter l.d
abbrev Move (Y : Type) := Step l.State (List Y) l.Letter l.Color
abbrev Log (Y : Type) := Turn l.State (List Y) l.Letter

def quota (n : Nat) :=
  let _ : Inhabited l.Letter := ⟨l.dummy⟩
  let _ : Inhabited l.Color := ⟨l.padding⟩
  stageBound l.palette l.d (List.replicate n l.alphabet).flatten

/-- Select the old representative of an enriched record. The dummy value
is never used on a complete block. -/
noncomputable def parent (fallback : Y) (label : Y → A) (x : l.Out Y) : Y := by
  classical
  exact if h : ∃ y ∈ block x, label y = l.prior x.2 then h.choose else fallback

theorem parent_spec (fallback : Y) (label : Y → A) (x : l.Out Y)
    (h : ∃ y ∈ block x, label y = l.prior x.2) :
    l.parent fallback label x ∈ block x ∧
    label (l.parent fallback label x) = l.prior x.2 := by
  unfold parent
  rw [dite_eq_left h]
  exact h.choose_spec

/-- All earlier tests are retained on projected representatives, and
new tests are read in this level's traversal direction. -/
def nextInv (fallback : Y) (label : Y → A) (old : List Y → Prop) (g : l.Move Y)
    (es : List (l.Out Y)) : Prop :=
  (∀ x ∈ es, l.parent fallback label x ∈ block x ∧
    label (l.parent fallback label x) = l.prior x.2) ∧
  old (es.map (l.parent fallback label)) ∧ g.Uniform (orient l.back es)

structure Result (fallback : Y) (label : Y → A) (old : List Y → Prop)
    (g : l.Move Y) (s : l.State) (bs : List (List Y)) (n : Nat)
    (ts : List (l.Log Y)) (cs : List (List (l.Out Y))) : Prop where
  played : g.Played s (orient l.back bs) ts
  retained : ((orient l.back cs).flatten.map actual).Sublist ts
  length : cs.length = n
  blocks : ∀ b ∈ cs, b.map Prod.snd = l.alphabet
  invariant : Invariant Prod.snd (l.nextInv fallback label old g) cs

theorem advance (fallback : Y) (label : Y → A) (old : List Y → Prop)
    (g : l.Move Y) (s : l.State) (bs : List (List Y)) (n : Nat)
    (inv : Invariant label old bs) (long : l.quota n ≤ bs.length) :
    ∃ ts cs, l.Result fallback label old g s bs n ts cs := by
  let _ : Inhabited l.Letter := ⟨l.dummy⟩
  let _ : Inhabited l.Color := ⟨l.padding⟩
  have bound : l.quota n ≤ (orient l.back bs).length := by
    unfold orient
    split <;> simpa using long
  obtain ⟨ts,zs,run,sub,spell,uni⟩ :=
    g.trajectory l.palette l.exhaustive l.d (List.replicate n l.alphabet).flatten
      s (orient l.back bs) bound
  obtain ⟨cs,rfl,len,all⟩ := split_blocks l.alphabet n zs spell
  have cover : ∀ b ∈ orient l.back cs, b.map Prod.snd = l.alphabet := by
    unfold orient
    split
    · exact fun b hb => all b (List.mem_reverse.mp hb)
    exact all
  have slot : (cs.flatten.map block).Sublist (orient l.back bs) := by
    have p := sub.map (fun t => t.1.2)
    rw [List.map_map,Step.blocks run] at p
    exact p
  refine ⟨ts,orient l.back cs,run,by rwa [orient_twice],?_,cover,?_,?_⟩
  · unfold orient
    split <;> simpa using len
  · intro b hb a
    exact List.mem_map.mp (show a ∈ b.map Prod.snd by rw [cover b hb]; exact l.full a)
  · intro es p
    have pick := p.orient_picks l.back
    rw [orient_twice] at pick
    have projected := (pick.flatten.map block).trans slot
    rw [orient_map,orient_iff] at projected
    have parentOK (x) (hx : x ∈ es) :=
      l.parent_spec fallback label x (inv.complete _ (projected.subset
        (List.mem_map.mpr ⟨x,hx,rfl⟩)) (l.prior x.2))
    exact ⟨parentOK, inv.holds _ ((Picks.map_pick es block _ (fun x hx =>
      (parentOK x hx).1)).extend projected),uni.sub pick.flatten⟩

end Level
end EH25.SweepOnline
