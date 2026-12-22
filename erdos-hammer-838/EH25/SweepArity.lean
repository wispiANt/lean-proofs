module

public import EH25.SweepOnline

/-! Ordinary finite Ramsey for arbitrary fixed arity, deduced from the
online strategy with a unit alphabet, and simultaneous thinning. -/

@[expose] public section
namespace EH25.SweepOnline
variable {X C I : Type}

private def record (f : List X → C) (x : X) : Row X C Unit :=
  (⟨x,fun ps => f (ps ++ [x])⟩,())

private theorem unit_play (s : Strategy X C Unit) (ys : List (Row X C Unit))
    (hist : List (Obs X C)) : Plays s hist ys := by
  induction ys generalizing hist with
  | nil => trivial
  | cons y ys ih => exact ⟨Subsingleton.elim _ _, ih _⟩

theorem stabilize (palette : List C) (full : ∀ c, c ∈ palette) (f : List X → C)
    (k : Nat) (xs : List X) (long : horizon palette.length k ≤ xs.length) :
    ∃ ys : List X, ys.Sublist xs ∧ ys.length = k ∧
      ∀ ps a b, (ps ++ [a,b]).Sublist ys → f (ps ++ [a]) = f (ps ++ [b]) := by
  obtain ⟨s,hs⟩ := fan_strategy X (List.replicate k ()) palette full
  obtain ⟨zs,sub,len,stable⟩ :=
    hs _ (unit_play s (xs.map (record f)) []) (by simpa using long)
  obtain ⟨ys,sy,rfl⟩ := List.sublist_map_iff.mp sub
  refine ⟨ys,sy,by simpa using congrArg List.length len,?_⟩
  intro ps a b p
  have u := p.map (record f)
  simp only [List.map_append,List.map_cons,List.map_nil] at u
  have eq := stable _ _ _ u
  rw [List.map_map,show key ∘ record f = id from rfl,List.map_id] at eq
  exact eq

private theorem peel {xs : List X} (ne : xs ≠ []) : ∃ ys y, xs = ys ++ [y] :=
  ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩

def need (r : Nat) : Nat → Nat → Nat
  | 0, k => k
  | d+1, k => horizon r (need r d k + 1)

def MonoAt (d : Nat) (f : List X → C) (xs : List X) :=
  ∃ c, ∀ ps : List X, ps.Sublist xs → ps.length = d → f ps = c

theorem arity (palette : List C) (full : ∀ c, c ∈ palette) (d k : Nat)
    (f : List X → C) (xs : List X) (long : need palette.length d k ≤ xs.length) :
    ∃ ys : List X, ys.Sublist xs ∧ k ≤ ys.length ∧ MonoAt d f ys := by
  induction d generalizing f xs with
  | zero =>
    refine ⟨xs,List.Sublist.refl _,long,f [],?_⟩
    intro ps _ hz
    rw [List.length_eq_zero_iff.mp hz]
  | succ d ih =>
    obtain ⟨ys,sub,len,stable⟩ := stabilize palette full f _ xs long
    obtain ⟨zs,z,rfl⟩ := peel (xs := ys) (by intro e; simp [e] at len)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
    obtain ⟨us,su,lu,c,hc⟩ := ih (fun ps => f (ps ++ [z])) zs (by omega)
    refine ⟨us,(su.trans (List.sublist_append_left _ _)).trans sub,lu,c,?_⟩
    intro as sa la
    obtain ⟨ps,a,rfl⟩ := peel (xs := as) (by intro e; simp [e] at la)
    have sp := sa.trans su
    have pair : (ps ++ [a,z]).Sublist (zs ++ [z]) := by
      simpa using sp.append_right [z]
    exact (stable _ _ _ pair).trans
      (hc _ ((List.sublist_append_left _ _).trans sa) (by simpa using la))

def multiNeed (r : Nat) (d : I → Nat) (k : Nat) : List I → Nat
  | [] => k
  | i::is => need r (d i) (multiNeed r d k is)

theorem all_arities (palette : List C) (full : ∀ c, c ∈ palette)
    (d : I → Nat) (k : Nat) (is : List I) (f : I → List X → C)
    (xs : List X) (long : multiNeed palette.length d k is ≤ xs.length) :
    ∃ ys : List X, ys.Sublist xs ∧ k ≤ ys.length ∧ ∀ i ∈ is, MonoAt (d i) (f i) ys := by
  induction is generalizing xs with
  | nil => exact ⟨xs,List.Sublist.refl _,long,by simp⟩
  | cons i is ih =>
    obtain ⟨zs,sz,lz,c,hc⟩ := arity palette full (d i) _ (f i) xs long
    obtain ⟨ys,sy,ly,all⟩ := ih zs lz
    refine ⟨ys,sy.trans sz,ly,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact ⟨c,fun ps sub => hc ps (sub.trans sy)⟩
    exact all _ m

end EH25.SweepOnline
