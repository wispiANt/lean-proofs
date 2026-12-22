module

public import EH25.SweepBatch
public import EH26.ProductMarked

/-! An alternating game for a fixed arena, using the earlier play
recursor. The state is a set of still possible words. At a time the
player provides a triangle table; the adversary gives a compatible
vector of child answers. At most one copy can be active. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt RealPlane

abbrev State := Word → Prop
abbrev Archive := Nat → Moves
abbrev Offer := Nat → Nat → Triangle
abbrev Reply := Nat → Nat

variable {k c : Nat} {A : Nat → Code}

namespace Arena
variable (a : Arena k c A)

def Compatible (W : State) (t : Nat) (b : Reply) (w : Word) :=
  W w ∧ ∀ r < c, b r = a.tree r t (key w r)

def enter (G : Archive) (t : Nat) (z : Offer) : Archive :=
  fun r s => if s = t then z r else G r s

def game : EH25.SweepOrder.Game Nat Offer Reply State Archive where
  legal t W b := ∃ w, a.Compatible W t b w
  update t W b := a.Compatible W t b
  save t _ G z _ := enter G t z

def Finish (w : Word) (G : Archive) :=
  ∃ p : Pt, ∃ I : Nat → Interval,
    (∀ r < c, LegalPlay (A r) (a.tree r) (key w r) (G r) p (I r)) ∧
    ∀ r s, r < s → s < c → Pos (fun n => ((I s).atN n).lo - ((I r).atN n).hi)

/-- The archive is only defined at visited times and in actual copies.
A completion supplies arbitrary values elsewhere. -/
def goal (W : State) (G : Archive) :=
  ∃ f : Word → Archive, (∀ w, W w → a.Finish w (f w)) ∧
    ∀ w, W w → ∀ r < c, ∀ t < a.stop, f w r t = G r t

def Plan (es : List Nat) (W : State) (G : Archive) :=
  ∃ f : Word → Archive, (∀ w, W w → a.Finish w (f w)) ∧
    (∀ w, W w → ∀ r < c, ∀ t < a.stop, t ∉ es → f w r t = G r t) ∧
    ∀ w v, W w → W v → ∀ t ∈ es,
      (∀ s ∈ es, s < t → ∀ r < c, a.tree r s (key w r) = a.tree r s (key v r)) →
      ∀ r < c, f w r t = f v r t

variable {a} {es : List Nat} {W : State} {G : Archive} {t : Nat}

private theorem glue (ht : t < a.stop) (order : ∀ s ∈ es, t < s)
    (z : Offer) (h : ∀ b, (∃ w, a.Compatible W t b w) →
      a.Plan es (a.Compatible W t b) (enter G t z)) : a.Plan (t::es) W G := by
  have valid (b : Reply) : a.Plan es (a.Compatible W t b) (enter G t z) := by
    by_cases p : ∃ w, a.Compatible W t b w
    · exact h b p
    · exact ⟨fun _ => G,fun w hw => False.elim (p ⟨w,hw⟩),
        fun w hw => False.elim (p ⟨w,hw⟩),fun w _ hw => False.elim (p ⟨w,hw⟩)⟩
  let reply := fun (w : Word) (r : Nat) =>
    if r < c then a.tree r t (key w r) else 0
  have comp (w : Word) (hw : W w) : a.Compatible W t (reply w) w :=
    ⟨hw,fun _ hr => if_pos hr⟩
  let f := fun w => (valid (reply w)).choose w
  have a' (w : Word) (hw : W w) (r : Nat) (hr : r < c) :
      f w r t = z r := by
    have ne : t ∉ es := fun p => Nat.lt_irrefl _ (order t p)
    have e := (valid (reply w)).choose_spec.2.1 w (comp w hw) r hr t ht ne
    simpa only [enter,if_true] using! e
  refine ⟨f,fun w hw => (valid (reply w)).choose_spec.1 _ (comp w hw),?_,?_⟩
  · intro w hw r hr s hs ns
    have ne : s ≠ t := fun e => ns (List.mem_cons.mpr (.inl e))
    have e := (valid (reply w)).choose_spec.2.1 w (comp w hw) r hr s hs
      (fun x => ns (List.mem_cons_of_mem _ x))
    simpa only [enter,if_neg ne] using! e
  · intro w v hw hv s hs hist r hr
    rcases List.mem_cons.mp hs with eq|m
    · rw [eq,a' w hw r hr,a' v hv r hr]
    · have same : reply w = reply v := by
        funext j
        unfold reply
        split
        · next hj => exact hist _ List.mem_cons_self (order _ m) j hj
        · rfl
      unfold f
      rw [same]
      exact (valid (reply v)).choose_spec.2.2 w v (same ▸ comp _ hw) (comp _ hv)
        s m (fun u hu => hist u (List.mem_cons_of_mem _ hu)) r hr

private theorem branch (order : ∀ s ∈ es, t < s) (p : a.Plan (t::es) W G) :
    ∃ z : Offer, ∀ b : Reply, (∃ w, a.Compatible W t b w) →
      a.Plan es (a.Compatible W t b) (enter G t z) := by
  obtain ⟨f,finish,early,causal⟩ := p
  by_cases h : ∃ w, W w
  · obtain ⟨w,hw⟩ := h
    refine ⟨fun r => f w r t,fun b _ => ⟨f,fun v hv => finish v hv.1,?_,?_⟩⟩
    · intro v hv r hr s hs ns
      by_cases e : s = t
      · subst s
        rw [enter,if_pos rfl]
        apply causal v w hv.1 hw _ List.mem_cons_self _ r hr
        intro u hu ut
        rcases List.mem_cons.mp hu with rfl|m
        · omega
        · have := order _ m
          omega
      · rw [enter,if_neg e]
        exact early v hv.1 _ hr _ hs (by simp [e,ns])
    · intro v u hv hu s hs hist r hr
      apply causal v u hv.1 hu.1 _ (List.mem_cons_of_mem _ hs) _ r hr
      intro j hj lt i hi
      rcases List.mem_cons.mp hj with eq|m
      · rw [eq]
        exact (hv.2 _ hi).symm.trans (hu.2 _ hi)
      · exact hist j m lt i hi
  · exact ⟨fun r => G r t,fun _ hw => False.elim (h ⟨hw.choose,hw.choose_spec.1⟩)⟩

theorem play_iff (order : es.Pairwise (· < ·)) (bound : ∀ t ∈ es, t < a.stop) :
    a.game.play es a.goal W G ↔ a.Plan es W G := by
  induction es generalizing W G with
  | nil =>
    rw [EH25.SweepOrder.Game.play]
    simp [goal,Plan]
  | cons t es ih =>
    obtain ⟨o,e⟩ := List.pairwise_cons.mp order
    have step (W : State) (G : Archive) := ih (W:=W) (G:=G) e (fun j hj => bound _ (List.mem_cons_of_mem _ hj))
    constructor
    · rintro ⟨z,h⟩
      exact glue (bound _ List.mem_cons_self) o z (fun b p => (step _ _).mp (h b p))
    · intro h
      obtain ⟨z,p⟩ := branch o h
      exact ⟨z,fun b l => (step _ _).mpr (p b l)⟩

end Arena

end EH26.Geo.Words.Game
