module

public import EH25.SweepBlocks

@[expose] public section

/-! The full online selection lemma, with a deterministic horizon.
No compactness, probability or infinite Ramsey theorem. -/
namespace EH25.SweepOnline
variable {B X C : Type}

/-- Tuple colors depend only on the letters strictly before the last role. -/
def Canonical (ys : List (Row X C B)) :=
  ∀ (ps qs : List (Row X C B)) a b, (ps ++ [a]).Sublist ys → (qs ++ [b]).Sublist ys →
    ps.map Prod.snd = qs.map Prod.snd → a.1.color (ps.map key) = b.1.color (qs.map key)

def blocksNeeded (r : Nat) (w : List B) :=
  multiNeed r List.length w.length (subwords w)

theorem from_blocks (palette : List C) (full : ∀ c, c ∈ palette) (w : List B)
    (bs : List (List (Row X C B))) (z : Row X C B)
    (len : blocksNeeded palette.length w ≤ bs.length)
    (spell : ∀ b ∈ bs, b.map Prod.snd = w) (stable : Stable (bs.flatten ++ [z])) :
    ∃ ys : List (Row X C B), ys.Sublist bs.flatten ∧ ys.map Prod.snd = w ∧ Canonical ys := by
  classical
  let f := fun v us => z.1.color ((read z v us).map key)
  obtain ⟨cs,sub,long,mono⟩ :=
    all_arities palette full List.length w.length (subwords w) f bs len
  have ok (b) (hb : b ∈ cs) : ∀ a ∈ w, a ∈ b.map Prod.snd := by
    rw [spell b (sub.subset hb)]
    exact fun _ h => h
  obtain ⟨out,letters,recover⟩ := select z w cs long ok
  have contained := out.trans (flatten_sub sub)
  refine ⟨_,contained,letters,?_⟩
  have replace (ps : List (Row X C B)) (a : Row X C B)
      (p : (ps ++ [a]).Sublist (read z w cs)) :
      a.1.color (ps.map key) = z.1.color (ps.map key) := by
    exact stable ps a z (by simpa using (p.trans contained).append_right [z])
  intro ps qs a b hp hq eq
  rw [replace _ _ hp, replace _ _ hq]
  have sp := (List.sublist_append_left _ _).trans hp
  have sq := (List.sublist_append_left _ _).trans hq
  have sv := sp.map Prod.snd
  rw [letters] at sv
  obtain ⟨us,su,lu,eu⟩ := recover ps sp
  obtain ⟨vs,sv',lv,ev⟩ := recover qs sq
  obtain ⟨c,hc⟩ := mono _ (subwords_mem sv)
  have pu := hc us su (by simpa using lu)
  have pv := hc vs sv' (by rw [eq]; simpa using lv)
  unfold f at pu pv
  rw [eu] at pu
  rw [eq,ev] at pv
  exact pu.trans pv.symm

def rounds [Inhabited B] (r : Nat) (w : List B) : List B :=
  (List.replicate (blocksNeeded r w) w).flatten ++ [default]

def onlineBound [Inhabited B] (r : Nat) (w : List B) :=
  horizon r (rounds r w).length

/-- The alphabet only needs a default letter. It can be infinite since
every strategy in this proof targets one fixed finite word. -/
theorem online [Inhabited B] (X : Type) (w : List B) (palette : List C)
    (full : ∀ c, c ∈ palette) :
    ∃ s : Strategy X C B, ∀ xs, Plays s [] xs → onlineBound palette.length w ≤ xs.length →
      ∃ ys : List (Row X C B), ys.Sublist xs ∧ ys.map Prod.snd = w ∧ Canonical ys := by
  obtain ⟨s,p⟩ := fan_strategy X (rounds palette.length w) palette full
  refine ⟨s,?_⟩
  intro xs play size
  obtain ⟨zs,sub,letters,stable⟩ := p xs play size
  obtain ⟨us,vs,rfl,hu,hv⟩ := List.map_eq_append_iff.mp letters
  obtain ⟨z,rfl,_⟩ := List.map_eq_singleton_iff.mp hv
  obtain ⟨bs,rfl,len,spell⟩ := split_blocks w _ us hu
  obtain ⟨ys,sy,lt,h⟩ := from_blocks palette full w bs z (Nat.le_of_eq len.symm) spell stable
  exact ⟨ys,(sy.trans (List.sublist_append_left _ _)).trans sub,lt,h⟩

/-- Any adaptive opponent producing the next observation after the past
can play for the full horizon against the strategy. -/
def Against (opp : List (Row X C B) → Obs X C) :
    List (Row X C B) → List (Row X C B) → Prop
  | _, [] => True
  | hist, a::xs => a.1 = opp hist ∧ Against opp (hist ++ [a]) xs

theorem encounter (s : Strategy X C B) (opp : List (Row X C B) → Obs X C)
    (n : Nat) (hist : List (Row X C B)) :
    ∃ xs : List (Row X C B), xs.length = n ∧ Plays s (hist.map Prod.fst) xs ∧
      Against opp hist xs := by
  induction n generalizing hist with
  | zero => exact ⟨[],rfl,trivial,trivial⟩
  | succ n ih =>
    let x := (opp hist,s (hist.map Prod.fst) (opp hist))
    obtain ⟨xs,len,play,oppPlay⟩ := ih (hist ++ [x])
    exact ⟨x::xs,by simp [len],⟨rfl,by simpa using play⟩,⟨rfl,oppPlay⟩⟩

end EH25.SweepOnline
