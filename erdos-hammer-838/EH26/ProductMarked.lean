module

public import EH26.ProductProject

/-! Deletion in the chronological triangle game. Omitted decisions
become empty times in the schedule. A fixed answer word simulates all
deleted copies, including their dependence on earlier public answers. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt

variable {c d k : Nat} {A B : Nat → Code}

theorem inject (e : Keep c d A B) {r s : Nat} (hr : r < d) (hs : s < d)
    (h : e.to r = e.to s) : r = s := by
  rcases Nat.lt_trichotomy r s with lt|eq|gt
  · have := e.inc _ _ lt hs
    omega
  · exact eq
  · have := e.inc _ _ gt hr
    omega

def Arena.restrict (g : Arena k c A) (e : Keep c d A B) : Arena k d B where
  stop := g.stop
  level := g.level
  tree r := g.tree (e.to r)
  order := g.order
  refine r hr := by
    rw [← e.code r hr]
    exact g.refine _ (e.bound _ hr)
  owner r hr s hs t x y hx hy a b := by
    rw [← e.code r hr] at hx
    rw [← e.code s hs] at hy
    exact inject e hr hs (g.owner _ (e.bound _ hr) _ (e.bound _ hs) _ _ _ hx hy a b)

noncomputable def Win.restrict (g : Win k c A) (e : Keep c d A B) : Win k d B where
  arena := g.arena.restrict e
  give w r := g.give (e.lift w) (e.to r)
  point w := g.point (e.lift w)
  band w r := g.band (e.lift w) (e.to r)
  publicMove w v hw hv t hist r hr := by
    apply g.publicMove _ _ (e.spells hw) (e.spells hv) _ _ _ (e.bound _ hr)
    intro j _
    by_cases p : ∃ s, s < d ∧ e.to s = j
    · obtain ⟨s,hs,rfl⟩ := p
      rw [e.reads _ _ hs,e.reads _ _ hs]
      exact hist s hs
    · intro u _
      simp only [key,Keep.lift,dif_neg p]
  plays w hw r hr := by
    have h := g.plays _ (e.spells hw) _ (e.bound _ hr)
    rw [e.reads _ _ hr,e.code _ hr] at h
    exact h
  separated w hw r s lt hs := g.separated _ (e.spells hw) _ _ (e.inc _ _ lt hs) (e.bound _ hs)

theorem mono {u v : Family} (m : Marked u) (k : u.k = v.k)
    (s : v.types.Sublist u.types) : Marked v := by
  intro N hN
  obtain ⟨c,A,p,⟨g⟩⟩ := m N hN
  have e (n : Nat) : (List.replicate n v.types).flatten.Sublist (List.replicate n u.types).flatten := by
    induction n with
    | zero => exact .slnil
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
      exact s.append ih
  obtain ⟨xs,t,b⟩ := List.exists_perm_sublist (e N) p.symm
  obtain ⟨rs,w,rfl⟩ := List.sublist_map_iff.mp b
  rw [k] at g
  refine ⟨rs.length,A ∘ atRank rs,?_,⟨g.restrict (restrictRanks A w)⟩⟩
  rwa [← List.map_map,list_at]

theorem hereditary : Compress.Hereditary Marked := by
  intro k _ u hu m v hv s
  exact mono m (((Family.all_iff k u).mp hu).1.trans ((Family.all_iff k v).mp hv).1.symm) s

end EH26.Geo.Words.Game
