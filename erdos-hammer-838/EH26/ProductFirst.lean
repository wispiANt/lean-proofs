module

public import EH26.ProductDeletion

/-! At the earliest different reply the separating copy determines
the edge stage. Even at ties every coordinate agrees on the prior
partition at this stage. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt Erdos838.Core

variable {c k m r : Nat} {A : Nat → Code} {i b : Nat → Nat} {w v : Word}
  {u : Family} {p : EH25.Opt.Point} {ts : List Word}

theorem legal (hu : u ∈ Family.all k) (hi : r ∈ u.menu.d.entries) :
    (u.entry r).Legal u.k (cap u.k) := by
  obtain ⟨rfl,h,_⟩ := (Family.all_iff _ _).mp hu
  exact ((Code.codes_iff _ _ _).mp (h.subset (u.entry_mem r (List.mem_range.mp hi)))).1

theorem Packed.spell (h : Packed u.menu p c i k m b ts) (hp : u.menu.Domain p)
    (hi : ∀ r ∈ List.range c, i r ∈ u.menu.d.entries) (hw : w ∈ ts) :
    Spells c (u.entry ∘ i) w := by
  have a := ((tables_iff _ _ _ List.nodup_range w).mp (h.words.subset hw)).1
  have t := supported (distrib hp hi).nonneg w a (h.pos w hw)
  intro r hr
  have g := List.mem_range.mpr hr
  have pos := t r g
  have mem := a r g
  cases e : w r with
  | none => rw [key,e]; exact Nat.zero_le _
  | some x =>
    rw [e] at mem pos
    have m : x ∈ u.menu.d.letters := by simpa [alphabet,padded] using mem
    have ok := (hp.2.1 _ (hi r g)).2
    rw [Menu.allowed,List.all_eq_true] at ok
    have a := ok x m
    rw [Bool.or_eq_true] at a
    rcases a with h|h
    · rw [key,e]
      exact of_decide_eq_true (p:=x < (u.entry (i r)).last) h
    · have v : p.law (i r) x = 0 := of_decide_eq_true h
      change 0 < p.law (i r) x at pos
      grind

theorem Packed.distinct {menu : Menu} (h : Packed menu p c i k m b ts)
    (hw : w ∈ ts) (hv : v ∈ ts) (ne : w ≠ v) :
    ∃ r < c, key w r ≠ key v r := by
  have a := ((tables_iff _ _ _ List.nodup_range w).mp (h.words.subset hw)).2
  have d := ((tables_iff _ _ _ List.nodup_range v).mp (h.words.subset hv)).2
  apply Classical.byContradiction
  intro no
  apply ne
  funext r
  by_cases hr : r < c
  · have e : Code.rank (w r) = Code.rank (v r) := Classical.byContradiction fun t => no ⟨r,hr,t⟩
    cases p : w r <;> cases q : v r <;> simp [p,q,Code.rank] at e ⊢ <;> grind
  · have m : r ∉ List.range c := by simp only [List.mem_range,hr,not_false_eq_true]
    exact (a r m).trans (d r m).symm

namespace Strategy
variable (g : Strategy c A)

structure First (w v : Word) (r : Nat) : Prop where
  bound : r < c
  diff : key w r ≠ key v r
  past : Past c g.time w v (g.time r (key w r) (key v r))

theorem exists_first (ne : ∃ r < c, key w r ≠ key v r) : ∃ r, g.First w v r := by
  let P := fun t => ∃ r < c, key w r ≠ key v r ∧ g.time r (key w r) (key v r) = t
  obtain ⟨s,hs,d⟩ := ne
  obtain ⟨_,⟨r,hr,e,rfl⟩,low⟩ := least (P:=P) ⟨_,s,hs,d,rfl⟩
  exact ⟨r,hr,e,fun i hi a => low _ ⟨i,hi,a,rfl⟩⟩

noncomputable def first (w v : Word) : Nat := by
  classical
  exact if h : ∃ r, g.First w v r then h.choose else 0

theorem first_ok (ne : ∃ r < c, key w r ≠ key v r) : g.First w v (g.first w v) := by
  have e := g.exists_first ne
  rw [first,dif_pos e]
  exact e.choose_spec

variable {g}

theorem First.reverse (h : g.First w v r) : g.First v w r := by
  refine ⟨h.bound,Ne.symm h.diff,?_⟩
  rw [g.symm]
  exact g.reverse h.past

theorem First.blocks (h : g.First w v r) (a : Spells c A w) (d : Spells c A v)
    (lt : key w r < key v r) {s : Nat} (hs : s < c) :
    let j := (A r).edge (key w r) (key v r)
    (A s).block j (key v s) = (A s).block j (key w s) := by
  intro j
  rcases Nat.lt_trichotomy (key w s) (key v s) with p|p|p
  · apply Eq.symm
    apply ((A s).same_block (Nat.le_of_lt p) j).mpr
    exact g.stages _ h.bound _ hs _ _ _ _ lt (d _ h.bound) p (d _ hs) (h.past s hs (by omega))
  · rw [p]
  · apply ((A s).same_block (Nat.le_of_lt p) j).mpr
    exact g.stages _ h.bound _ hs _ _ _ _ lt (d _ h.bound) p (a _ hs)
      (by rw [g.symm s]; exact h.past s hs (by omega))

theorem First.agree {g : Strategy c (u.entry ∘ i)} (h : g.First w v r)
    (a : Spells c (u.entry ∘ i) w) (d : Spells c (u.entry ∘ i) v)
    (lt : key w r < key v r) :
    let j := (u.entry (i r)).edge (key w r) (key v r)
    Agree (List.range c) (obs u.menu i j) w v := by
  intro j s hs
  unfold obs
  split
  · rfl
  · exact congrArg Code.letter (h.blocks a d lt (List.mem_range.mp hs))

end Strategy

end EH26.Geo.Words
