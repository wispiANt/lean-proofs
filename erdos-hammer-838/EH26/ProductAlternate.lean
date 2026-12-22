module

public import EH26.ProductPlay

/-! Identification of the complete-word strategy with the alternating
game at each fixed schedule, including empty schedules and dummy times. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt RealPlane

variable {k c : Nat} {A : Nat → Code}

theorem LegalPlay.replace {a : Code} {q : Tree} {y : Nat} {M N : Moves}
    {p : Pt} {I : Interval} (h : LegalPlay a q y M p I)
    (e : ∀ t, 0 < q t y → N t = M t) : LegalPlay a q y N p I := by
  constructor
  · intro t ht
    rw [e t ht]
    exact h.horizontal t ht
  · intro t ht
    rw [e t ht]
    exact h.three t ht
  · intro s t lt ht l b r lb br hr u v w z
    have hs : 0 < q s y := by omega
    rw [e s hs,e t ht]
    exact h.mixedLeft s t lt ht l b r lb br hr u v w z
  · intro s t lt ht l b r lb br hr u v w z
    have hs : 0 < q s y := by omega
    rw [e s hs,e t ht]
    exact h.mixedRight s t lt ht l b r lb br hr u v w z
  · intro t ht
    rw [e t ht]
    exact h.own t ht
  · intro t ht
    rw [e t ht]
    exact h.leftBand t ht
  · intro t ht
    rw [e t ht]
    exact h.rightBand t ht

def zero : Pt := embed ⟨0,0⟩
def emptyArchive : Archive := fun _ _ _ => ⟨zero,zero,zero⟩

def Arena.Won (a : Arena k c A) :=
  a.game.play (List.range a.stop) a.goal (Spells c A) emptyArchive

theorem Win.won (g : Win k c A) : g.arena.Won := by
  apply (Arena.play_iff List.pairwise_lt_range (fun _ m => List.mem_range.mp m)).mpr
  refine ⟨g.give,fun w hw => ⟨g.point w,g.band w,g.plays w hw,g.separated w hw⟩,
    fun _ _ _ _ _ ht ne => False.elim (ne (List.mem_range.mpr ht)),?_⟩
  intro w v hw hv t ht h r hr
  exact g.publicMove _ _ hw hv _ (fun j hj s hs =>
    h s (List.mem_range.mpr (Nat.lt_trans hs (List.mem_range.mp ht))) hs _ hj) _ hr

theorem Arena.win {a : Arena k c A} (ha : a.Won) : ∃ g : Win k c A, g.arena = a := by
  obtain ⟨f,p,_,causal⟩ := (Arena.play_iff List.pairwise_lt_range
    (fun _ m => List.mem_range.mp m)).mp ha
  have h0 : Spells c A (fun _ => none) := fun _ _ => Nat.zero_le _
  obtain ⟨_,I₀,_⟩ := p _ h0
  have t (w : Word) : ∃ v : Pt × (Nat → Interval), Spells c A w →
      (∀ r < c, LegalPlay (A r) (a.tree r) (key w r) (f w r) v.1 (v.2 r)) ∧
      ∀ r s, r < s → s < c → Pos (fun n => ((v.2 s).atN n).lo - ((v.2 r).atN n).hi) := by
    by_cases h : Spells c A w
    · obtain ⟨x,I,u⟩ := p w h
      exact ⟨(x,I),fun _ => u⟩
    · exact ⟨(zero,I₀),fun g => False.elim (h g)⟩
  obtain ⟨out,legal⟩ := Classical.axiomOfChoice t
  refine ⟨⟨a,(fun w r s => if s < a.stop then f w r s else emptyArchive r s),
    fun w => (out w).1,fun w => (out w).2,?_,?_,fun w hw => (legal w hw).2⟩,rfl⟩
  · intro w v hw hv j d r hr
    split
    · next hj => exact causal _ _ hw hv _ (List.mem_range.mpr hj) (fun s _ hs i hi => d i hi s hs) r hr
    · rfl
  · intro w hw r hr
    apply ((legal w hw).1 _ hr).replace
    intro j hj
    exact if_pos ((a.refine _ hr).finite _ _ (hw r hr) hj).1

end EH26.Geo.Words.Game
