module

public import EH26.ProductDigits

/-! Compact the two discrete parts of a schedule simultaneously.
Every legal word remains legal and sees exactly the same triangles. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt RealPlane

variable {k c : Nat} {A : Nat → Code}
namespace Arena
variable (a : Arena k c A) {r : Nat}

theorem compressed (r : Nat) (hr : r < c) :
    Refinement k a.calendar.length (a.level ∘ a.tick) (A r) (a.reply r) := by
  have h := a.refine _ hr
  constructor
  · exact h.legal
  · intro j x hx p
    exact ⟨a.timed hr hx p,(h.finite _ _ hx ((a.positive hx).mp p)).2⟩
  · intro j x y hx hy p
    have z := a.timed hr hx p
    rw [a.positive hy,h.active _ _ _ hx hy ((a.positive hx).mp p)]
    exact ⟨a.earlier z hx hy,a.restore hr hx hy⟩
  · intro j x y xy hy px py
    have hx : x ≤ (A r).last := by omega
    exact digit_mono _ (h.order _ _ _ xy hy ((a.positive hx).mp px) ((a.positive hy).mp py))
  · intro j x hx px
    obtain ⟨y,hy,py,e⟩ := h.splits _ _ hx ((a.positive hx).mp px)
    exact ⟨y,hy,(a.positive hy).mpr py,fun u => e ((a.equal hx hy).mp u)⟩
  · intro x y xy hy j
    have hx : x ≤ (A r).last := by omega
    rw [h.partition _ _ xy hy j]
    constructor
    · intro p t ht
      exact (a.equal hx hy).mpr (p _ ht)
    · intro p t ht
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,_,rfl⟩ := a.visible hr hx hy ne
      exact ne ((a.equal hx hy).mp (p _ ht))

noncomputable def compact : Arena k c A where
  stop := a.calendar.length
  level := a.level ∘ a.tick
  tree := a.reply
  order i j le hj := by
    apply a.order _ _ _ (a.tick_bound hj)
    rcases Nat.eq_or_lt_of_le le with e|l
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (a.inc l hj)
  refine := a.compressed
  owner r hr s hs j x y hx hy px py := a.owner _ hr _ hs _ _ _ hx hy
    ((a.positive hx).mp px) ((a.positive hy).mp py)

noncomputable def replay (r : Nat) (M : Moves) : Moves :=
  fun j d => M (a.tick j) (label ((A r).last+1) (a.tree r (a.tick j)) d)

theorem replay_eq {x : Nat} (hx : x ≤ (A r).last) (M : Moves) (j : Nat) :
    a.replay r M j (a.reply r j x) = M (a.tick j) (a.tree r (a.tick j) x) := by
  rw [replay,reply,label_read (Nat.lt_succ_of_le hx)]

theorem replay_play {y : Nat} {M : Moves} {p : Pt} {I : Interval}
    (hr : r < c) (hy : y ≤ (A r).last)
    (h : LegalPlay (A r) (a.tree r) y M p I) :
    LegalPlay (A r) (a.reply r) y (a.replay r M) p I := by
  constructor
  · intro j py x z xz hz px lt
    have hx : x ≤ (A r).last := by omega
    rw [a.replay_eq hx,a.replay_eq hz]
    exact h.horizontal _ ((a.positive hy).mp py) _ _ xz hz ((a.positive hx).mp px) ((a.less hz).mp lt)
  · intro j py x b z xb bz hz px lt gt
    have hx : x ≤ (A r).last := by omega
    have hb : b ≤ (A r).last := by omega
    rw [a.replay_eq hx,a.replay_eq hb,a.replay_eq hz]
    exact h.three _ ((a.positive hy).mp py) _ _ _ xb bz hz
      ((a.positive hx).mp px) ((a.less hb).mp lt) ((a.less hz).mp gt)
  · intro i j ij py x b z xb bz hz px lt eq same pb gt
    have hx : x ≤ (A r).last := by omega
    have hb : b ≤ (A r).last := by omega
    rw [a.replay_eq hx,a.replay_eq hb,a.replay_eq hz]
    exact h.mixedLeft _ _ (a.inc ij (a.timed hr hy py)) ((a.positive hy).mp py) _ _ _ xb bz hz
      ((a.positive hx).mp px) ((a.less hb).mp lt) ((a.equal hb hz).mp eq)
      ((a.equal hy hb).mp same) ((a.positive hb).mp pb) ((a.less hz).mp gt)
  · intro i j ij py x b z xb bz hz pb gt eq same px lt
    have hx : x ≤ (A r).last := by omega
    have hb : b ≤ (A r).last := by omega
    rw [a.replay_eq hx,a.replay_eq hb,a.replay_eq hz]
    exact h.mixedRight _ _ (a.inc ij (a.timed hr hy py)) ((a.positive hy).mp py) _ _ _ xb bz hz
      ((a.positive hb).mp pb) ((a.less hz).mp gt) ((a.equal hx hb).mp eq)
      ((a.equal hy hb).mp same) ((a.positive hx).mp px) ((a.less hb).mp lt)
  · intro j p
    rw [a.replay_eq hy]
    exact h.own _ ((a.positive hy).mp p)
  · intro j py x xy px lt
    have hx : x ≤ (A r).last := by omega
    rw [a.replay_eq hx]
    exact h.leftBand _ ((a.positive hy).mp py) _ xy ((a.positive hx).mp px) ((a.less hy).mp lt)
  · intro j py z yz hz gt
    rw [a.replay_eq hz]
    exact h.rightBand _ ((a.positive hy).mp py) _ yz hz ((a.less hz).mp gt)

end Arena

noncomputable def Win.compact (g : Win k c A) : Win k c A where
  arena := g.arena.compact
  give w r := g.arena.replay r (g.give w r)
  point := g.point
  band := g.band
  publicMove w v hw hv j hist r hr := by
    have e := g.publicMove w v hw hv (g.arena.tick j) (fun s hs =>
      g.arena.restore hs (hw s hs) (hv s hs) (hist s hs)) r hr
    unfold Arena.replay
    rw [e]
  plays w hw r hr := g.arena.replay_play hr (hw _ hr) (g.plays w hw r hr)
  separated := g.separated

structure Small (a : Arena k c A) : Prop where
  times : a.stop ≤ c*(cap k - 1)
  stages : ∀ t < a.stop, 0 < a.level t ∧ a.level t < k
  children : ∀ r < c, ∀ t x, a.tree r t x ≤ (A r).last+1

theorem Arena.small (a : Arena k c A) : Small a.compact := by
  refine ⟨a.slots,?_,fun _ _ _ _ => digit_bound _ _ _⟩
  intro j hj
  have h : a.tick j ∈ a.calendar := by
    rw [a.tick_get hj]
    exact List.getElem_mem hj
  obtain ⟨r,hr,x,hx,p⟩ := a.live.mp h
  exact ((a.refine r hr).finite _ _ hx p).2

end EH26.Geo.Words.Game
