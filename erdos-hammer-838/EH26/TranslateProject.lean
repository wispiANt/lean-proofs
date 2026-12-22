module

public import EH26.TranslateCompact

/-! Replay compact local histories in the original public strategy. A
difference in any earlier global reply has an earlier local witness. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n c : Nat} {A : Nat → EH25.Opt.Code}
    (d : Ranking u n c A) (a : Arena u.k c A)


def spell (w : Leaves u) : Word := by
  classical
  exact fun i => if h : ∃ x, x.1 < n ∧ d.rank x = i then
    EH25.Opt.Code.letter (w h.choose) else none

theorem spell_eq (w : Leaves u) (x : Place u) (hx : x.1 < n) :
    key (spell d w) (d.rank x) = w x := by
  have h : ∃ y, y.1 < n ∧ d.rank y = d.rank x := ⟨x,hx,rfl⟩
  rw [key,spell,dif_pos h,EH25.Opt.Code.rank_letter,d.inj _ _ h.choose_spec.1 hx h.choose_spec.2]

theorem spells {w : Leaves u} (h : Fits n w) : Spells c A (spell d w) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := d.sur i hi
  rw [spell_eq d _ _ hx,d.code _ hx]
  exact h x hx

theorem history {w v : Leaves u} (hw : Fits n w) (hv : Fits n v) {x : Visit u}
    (hist : ∀ y : Visit u, y.1 < n → rawRel (board d a).chron y x →
      reply (board d a) w y = reply (board d a) v y) (i : Nat) (hi : i < c) :
    SamePast (a.tree i) (stamp d a x) (key (spell d w) i) (key (spell d v) i) := by
  obtain ⟨z,hz,rfl⟩ := d.sur i hi
  rw [spell_eq d _ _ hz,spell_eq d _ _ hz]
  intro t ht
  let g := isolated d a z hz
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,hj,eq⟩ := g.visible (r:=0) (by decide) (hw z hz) (hv z hz) ne
  have lim : j < width u := Nat.lt_of_lt_of_le hj (local_length (b:=z.2) g)
  let y : Visit u := (z.1,z.2,⟨j,lim⟩)
  have l : stamp d a y < stamp d a x := by
    rw [stamp_eq d a y hz]
    exact eq.symm ▸ ht
  have e := hist y hz ((earlier d a y x).mpr (.inl l))
  change (localLabel d a z.1 z.2).q 0 j (w z) = (localLabel d a z.1 z.2).q 0 j (v z) at e
  rw [local_eq _ _ _ hz _ _ (hw z hz),local_eq _ _ _ hz _ _ (hv z hz)] at e
  have p := (g.equal (r:=0) (j:=j) (hw z hz) (hv z hz)).mp e
  rw [eq] at p
  exact ne p

variable (g : Win u.k c A)

def offers (w : Leaves u) (i : Nat) (b : Slot u) : Moves :=
  let M := g.give (spell d w) (d.rank (i,b))
  if hi : i < n then (isolated d g.arena (i,b) hi).replay 0 M else M

def record (w : Leaves u) : ArchiveR u :=
  fun i => saved (paintMoves (offers d g w i))

theorem shared : Causal (board d g.arena) n (record d g) := by
  intro w v hw hv x hx hist
  have same := g.publicMove _ _ (spells d hw) (spells d hv) _
    (history d g.arena hw hv hist) _ (d.inside (place x) hx)
  rw [stamp_eq _ _ _ hx] at same
  funext i j
  simp only [record,saved,paintMoves,offers,dif_pos hx,Arena.replay]
  unfold place at same
  rw [same]

theorem local_play {w : Leaves u} (h : Fits n w) (x : Place u) (hx : x.1 < n) :
    LegalPlay (kind x.2) ((localLabel d g.arena x.1 x.2).q 0) (w x) (offers d g w x.1 x.2)
      (g.point (spell d w)) (g.band (spell d w) (d.rank x)) := by
  let z := isolated d g.arena x hx
  have ok := g.plays _ (spells d h) _ (d.inside x hx)
  rw [d.code _ hx,spell_eq d _ x hx] at ok
  have p := z.replay_play (r:=0) (M:=g.give (spell d w) (d.rank x)) (by decide) (h x hx) ok
  rw [offers,dif_pos hx]
  exact Render.transport p (h x hx) (local_eq _ _ x hx) (fun _ _ _ _ => rfl)

theorem finish {w : Leaves u} (h : Fits n w) :
    Finish (board d g.arena) n w (record d g w) := by
  let p := g.point (spell d w)
  let I := fun i b => g.band (spell d w) (d.rank (i,b))
  refine ⟨point (pairNames (Render.name p)),
    fun i => bands fun b => pairNames (Render.endpoints (I i b)),?_,?_,?_⟩
  · intro x _
    exact (I x.1 x.2).openGap
  · intro x hx
    exact encode x.2 (good_of (member d g.arena _ hx) _) (h x hx)
      (offers d g w x.1) p (I x.1) (local_play d g h x hx)
  · intro x y _ hy lt
    exact g.separated _ (spells d h) (d.rank x) (d.rank y) (of_decide_eq_true lt) (d.inside y hy)

theorem from_win : (spec u).rawWin n (board d g.arena) := by
  have ord := ordered d g.arena
  obtain ⟨xs,l⟩ := listing_of_linear (nodes u) all_nodes ord.chron
  exact raw_of (member d g.arena) ord ⟨record d g,shared d g,fun _ => finish d g⟩ l

theorem to_marked (h : Marked u) : (spec u).marked := by
  intro i hi
  obtain ⟨c,A,p,⟨g⟩⟩ := h i hi
  obtain ⟨d⟩ := ranking_of_perm p
  exact ⟨_,from_win d g⟩

end EH26.Geo.Words.Game.Translate
