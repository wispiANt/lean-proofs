module

public import EH26.TranslateExpand

/-! Compress the calendar separately in each copy. A compact local time
is ordered by its original public time. Padding is postponed to stop. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n c : Nat} {A : Nat → EH25.Opt.Code}
    (d : Ranking u n c A) (a : Arena u.k c A)


def isolated (x : Place u) (hx : x.1 < n) :
    Arena u.k 1 (fun _ => kind x.2) where
  stop := a.stop
  level := a.level
  tree _ := a.tree (d.rank x)
  order := a.order
  refine _ _ := by
    have h := a.refine _ (d.inside x hx)
    rw [d.code x hx] at h
    exact h
  owner i hi j hj _ _ _ _ _ _ _ := by omega

def localLabel (i : Nat) : Label u := fun b =>
  if h : i < n then Render.clip (isolated d a (i,b) h).compact else blankSchedule

theorem local_length {b : Slot u} (g : Arena u.k 1 (fun _ => kind b)) :
    g.calendar.length ≤ width u := by
  have h := Render.capacity g
  have e : (Render.boundaries 1 (fun _ => kind b)).length = (kind b).last := by
    simp [Render.boundaries,List.range_succ]
  rw [e] at h
  exact Nat.le_trans h (Nat.le_of_lt (kind_lt b))

theorem member (i : Nat) (hi : i < n) : localLabel d a i ∈ labels u := by
  apply (labels_iff _).mpr
  intro b
  rw [localLabel,dif_pos hi]
  let g := isolated d a (i,b) hi
  apply List.mem_filter.mpr
  refine ⟨Render.clip_mem _ g.small (Render.capacity g),decide_eq_true
    ⟨Render.clip_ok _ g.small,?_,?_⟩⟩
  · exact local_length (b:=b) g
  · intro t _ y hy
    have h : y ≤ ((fun _ : Nat => kind b) 0).last := hy
    rw [Render.clip_q g.compact 0 (by decide) t y h]
    exact Nat.le_trans (g.small.children 0 (by decide) t y) (kind_lt b)

theorem local_eq (x : Place u) (hx : x.1 < n) (t y : Nat) (hy : y ≤ (kind x.2).last) :
    (localLabel d a x.1 x.2).q 0 t y = (isolated d a x hx).reply 0 t y := by
  rw [localLabel,dif_pos hx]
  exact Render.clip_q _ 0 (by decide) _ _ hy

def stamp (x : Visit u) :=
  if hx : x.1 < n then (isolated d a (place x) hx).tick x.2.2 else a.stop

theorem stamp_eq (x : Visit u) (hx : x.1 < n) :
    stamp d a x = (isolated d a (place x) hx).tick x.2.2 := dif_pos hx

theorem height_eq (x : Visit u) (hx : x.1 < n) :
    height (localLabel d a x.1) x.2 =
      if stamp d a x < a.stop then a.level (stamp d a x) else 0 := by
  let g := isolated d a (place x) hx
  rw [stamp_eq d a x hx,height,localLabel,dif_pos hx]
  change (if x.2.2.val < g.calendar.length then
    (if x.2.2.val < g.calendar.length then g.level (g.tick x.2.2) else 0) else 0) =
    if g.tick x.2.2 < g.stop then g.level (g.tick x.2.2) else 0
  have h : g.tick x.2.2 < g.stop ↔ x.2.2.val < g.calendar.length :=
    ⟨g.tick_inside,g.tick_bound⟩
  simp only [h]; split <;> rfl

def first (x y : Visit u) :=
  stamp d a x < stamp d a y ∨ (stamp d a x = stamp d a y ∧
    (x.2.2.val < y.2.2.val ∨ (x.2.2.val = y.2.2.val ∧ d.rank (place x) < d.rank (place y))))

instance (x y : Visit u) : Decidable (first d a x y) := by unfold first; infer_instance

def board : Board u := ⟨localLabel d a,fun x y => decide (first d a x y),d.sl⟩

theorem earlier (x y : Visit u) : rawRel (board d a).chron x y ↔ first d a x y :=
  decide_eq_true_iff

theorem linear : Linear (board d a).chron n := by
  constructor
  · intro x _
    rw [earlier,first]; omega
  · intro x y hx hy
    rw [earlier,earlier,first,first]
    by_cases e : d.rank (place x) = d.rank (place y)
    · by_cases j : x.2.2.val = y.2.2.val
      · have k := d.inj _ _ hx hy e
        exact .inl (Prod.ext (show (place x).1 = (place y).1 from congrArg Prod.fst k) (Prod.ext (show (place x).2 = (place y).2 from congrArg Prod.snd k) (Fin.ext j)))
      · omega
    · omega
  · intro x y z _ _ _
    rw [earlier,earlier,earlier,first,first,first]
    omega

theorem ordered : Orders (precedence u) n (board d a) := by
  refine ⟨linear d a,d.linear,?_⟩
  intro x y hx hy l
  rw [earlier,first]
  simp only [rel,precedence,board,decide_eq_true_eq,height_eq d a x hx,height_eq d a y hy] at l
  rcases l with lt|⟨ij,eq,lt⟩
  · left
    apply Nat.lt_of_not_ge
    intro le
    by_cases k : stamp d a x < a.stop
    · have h := a.order _ _ le k
      rw [if_pos k,if_pos (Nat.lt_of_le_of_lt le k)] at lt
      omega
    · rw [if_neg k] at lt; omega
  · have p : place x = place y := Prod.ext (Nat.compare_eq_eq.mp ij) eq
    have le : stamp d a x ≤ stamp d a y := by
      rw [stamp_eq d a x hx,stamp_eq d a y hy]
      let g := isolated d a (place x) hx
      have go (i j : Nat) (h : i < j) : g.tick i ≤ g.tick j := by
        by_cases hj : j < g.calendar.length
        · exact Nat.le_of_lt (g.inc h hj)
        · have e : g.tick j = g.stop := if_neg hj
          rw [e]
          by_cases hi : i < g.calendar.length
          · exact Nat.le_of_lt (g.tick_bound hi)
          · exact Nat.le_of_eq (if_neg hi)
      have same : (isolated d a (place y) hy).tick = g.tick := by
        have hh : (place y).1 < n := hy
        change (isolated d a (place y) hh).tick = _
        revert hh; rw [← p]; intro; rfl
      rw [same]
      exact go _ _ lt
    omega

end EH26.Geo.Words.Game.Translate
