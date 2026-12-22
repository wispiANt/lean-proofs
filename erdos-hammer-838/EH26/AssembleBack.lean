module

public import EH26.AssembleDelay

/-! Construct the global arena from local schedules and a compatible
chronology. All nodes, including the padded ones, get a separate time. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes
variable {u : Family} {n c : Nat} {A : Nat → EH25.Opt.Code} {r : Board u}
    (d : Ranking u n c A) (l : Timeline r n)

def Timeline.tree (i t : Nat) : Nat → Nat :=
  match l.xs[t]? with
  | none => fun _ => 0
  | some z => if d.rank (z.1,z.2.1) = i then (r.label z.1 z.2.1).q 0 z.2.2 else fun _ => 0

theorem Timeline.read (x : Place u) (hx : x.1 < n) (j : Fin (width u)) :
    l.tree d (d.rank x) (l.tick x j) = (r.label x.1 x.2).q 0 j := by
  rw [tree,tick,l.atTime _ hx]
  exact if_pos rfl

theorem Timeline.active (i t y : Nat) (p : 0 < l.tree d i t y) :
    ∃ x : Place u, x.1 < n ∧ d.rank x = i ∧ ∃ j : Fin (width u), l.tick x j = t := by
  unfold tree at p
  cases e : l.xs[t]? with
  | none => simp [e] at p
  | some z =>
    obtain ⟨b,m⟩ := l.cover t z e
    rw [e] at p
    by_cases eq : d.rank (z.1,z.2.1) = i
    · exact ⟨(z.1,z.2.1),b,eq,z.2.2,m⟩
    · simp [eq] at p

theorem Timeline.live (x : Place u) (hx : x.1 < n) (t y : Nat) (p : 0 < l.tree d (d.rank x) t y) :
    ∃ j : Fin (width u), l.tick x j = t := by
  obtain ⟨w,b,e,m⟩ := l.active d _ _ _ p
  rwa [← d.inj _ _ b hx e]

theorem Timeline.owner (i j t x y : Nat) (p : 0 < l.tree d i t x)
    (q : 0 < l.tree d j t y) : i = j := by
  obtain ⟨a,b,rfl,k,e⟩ := l.active d _ _ _ p
  obtain ⟨z,f,rfl,g,w⟩ := l.active d _ _ _ q
  have m : l.xs[l.tick a k]? = some (a.1,a.2,k) := l.atTime _ b
  rw [e,← w,tick,l.atTime _ f] at m
  have eq : z = a := congrArg (fun x : Visit u => (x.1,x.2.1)) (Option.some.inj m)
  rw [eq]

theorem Timeline.refine (h : Orders (precedence u) n r)
    (m : ∀ i, i < n → r.label i ∈ labels u) (i : Nat) (hi : i < c) :
    Refinement u.k l.xs.length l.level (A i) (l.tree d i) := by
  obtain ⟨x,hx,rfl⟩ := d.sur _ hi
  have gd := good_of (m _ hx) x.2
  let s := r.label x.1 x.2
  have bound : s.stop ≤ width u := gd.2.1
  let f := fun j : Fin s.stop => (⟨j.val,Nat.lt_of_lt_of_le j.isLt bound⟩ : Fin (width u))
  rw [d.code _ hx]
  refine delayed (refine_of gd) (fun j => l.tick x (f j))
    (fun _ => l.in_range _ hx _) (fun _ _ p => l.inc h _ hx _ _ p)
    (fun j => l.tick_level _ hx _ j.isLt) (fun _ => l.read d _ hx _) ?_
  intro t y _ pos
  obtain ⟨j,rfl⟩ := l.live d _ hx _ _ pos
  rw [l.read d _ hx] at pos
  exact ⟨⟨j.val,Render.Schedule.timed pos⟩,rfl⟩

theorem expand_arena (h : Orders (precedence u) n r)
    (m : ∀ i, i < n → r.label i ∈ labels u) :
    ∃ a : Arena u.k c A, ∃ time : Visit u → Nat,
      (∀ x y, x.1 < n → y.1 < n → (rawRel r.chron x y ↔ time x < time y)) ∧
      (∀ x : Place u, x.1 < n → ∀ j : Fin (width u),
        a.tree (d.rank x) (time (x.1,x.2,j)) = (r.label x.1 x.2).q 0 j) ∧
      (∀ x : Place u, x.1 < n → ∀ t y, y ≤ (A (d.rank x)).last →
        0 < a.tree (d.rank x) t y → ∃ j : Fin (width u), time (x.1,x.2,j) = t) := by
  obtain ⟨a⟩ := timeline h
  exact ⟨⟨a.xs.length,a.level,a.tree d,a.anti h,a.refine d h m,
    fun i _ j _ => fun t x y _ _ => a.owner d i j t x y⟩,
    a.time,a.lt,a.read d,fun x hx t y _ => a.live d x hx t y⟩

end EH26.Geo.Words.Game.Translate
