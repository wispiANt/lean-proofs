module

public import Green24.Envelope

@[expose] public section

namespace Green24

def Window (h : Profile) (m : Nat) (e : Int) (w : Cell) :=
  w.mass ≤ cutoff m h ∧ (w.mass=0 ∨ Critical m h.total w.mass (h.direct e w))

def Together (h : Profile) (m : Nat) (u v : Cell) :=
  let bonusTerm := H (m-u.mass)+H (m-v.mass)
  min h.directLimit h.sameCap + h.direct 1 u + h.direct 2 v + bonusTerm ≤ m*m ∨
    h.paidCap + h.adjusted 1 u + h.adjusted 2 v + bonusTerm ≤ m*m

/-- A bounded problem in natural numbers. Every coordinate is at most m.
The empty cell can stand for an outside column that is not critical. -/
def FiniteCase (m : Nat) : Prop :=
  ∀ h : Profile, h.sum.mass=m → 0 < h.sum.d → h.sum.d ≤ 26 →
    h.sum.d ≤ h.sum.c → ¬ Large h.sum.c h.sum.d → 0 < h.total →
    histOK m h = false → testBoth m h = false →
    ∀ u v : Cell, Window h m 1 u → Window h m 2 v →
    0 < u.mass+v.mass → Together h m u v

variable {B U V W : List Int} {P : List Copy}

theorem Data.window (D : Data B U V P) (p : Int) {e : Int} (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
    let h := profile p B
    let m := B.length
    ∃ w : Cell, Window h m e w ∧
      (Critical m h.total W.length (cnt P e) → 0 < w.mass) ∧
      cnt P e + H (m-W.length) ≤ h.direct e w + H (m-w.mass) ∧
      cnt P e + H (m-W.length) ≤ h.adjusted e w + H (m-w.mass) + penalty P p e B W := by
  dsimp only
  rw [profile_total]
  by_cases t : Critical B.length (Total B) W.length (cnt P e)
  · have w := D.cutoff p he toW t
    have eq : (cell p (negs W)).mass=W.length := by simp [negs]
    obtain ⟨a,b⟩ := D.options p he toW
    refine ⟨cell p (negs W),?_,?_,?_,?_⟩
    · unfold Window
      rw [eq,profile_total]
      exact ⟨w,.inr (t.mono a)⟩
    · exact fun _ => eq.symm ▸ t.1
    · rw [eq]; omega
    · rw [eq]; omega
  · have h := D.noncrit_cap he toW t
    refine ⟨⟨0,0,0⟩,⟨Nat.zero_le _,.inl rfl⟩,fun k => False.elim (t k),?_,?_⟩ <;>
      rw [show Cell.mass ⟨0,0,0⟩=0 by rfl,Nat.sub_zero] <;> unfold H at * <;> omega

theorem Data.finite_case (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (dp : 0 < (minor p B).length) (small : (minor p B).length ≤ 26)
    (ord : (minor p B).length ≤ (major p B).length)
    (reg : ¬Large (major p B).length (minor p B).length) (pos : 0 < Total B)
    (ct : Critical B.length (Total B) U.length (cnt P 1) ∨
      Critical B.length (Total B) V.length (cnt P 2))
    (check : FiniteCase B.length) : Budget B.length U.length V.length P.length := by
  have cp : 0 < (major p B).length := by omega
  by_cases a : histOK B.length (profile p B) = true
  · exact D.hist_ok st p cp dp ct a
  by_cases b : testBoth B.length (profile p B) = true
  · exact D.testBoth_ok st p cp dp ct b
  obtain ⟨u,gu,pu,x,z⟩ := D.window p (.inl rfl) (W := U) (fun _ => D.first)
  obtain ⟨v,gv,pv,y,w⟩ := D.window p (.inr rfl) (W := V) (fun _ => D.second)
  rw [profile_total] at pu pv
  have width : 0 < u.mass+v.mass := by
    rcases ct with c|c
    · have := pu c; omega
    have := pv c; omega
  have q := check (profile p B) (by rw [profile_sum,cell_mass])
    (by rw [profile_sum]; exact dp) (by rw [profile_sum]; exact small)
    (by rw [profile_sum,cell_c]; exact ord) (by rw [profile_sum,cell_c]; exact reg)
    (by rw [profile_total]; exact pos) (by simpa using a) (by simpa using b) u v gu gv width
  obtain ⟨r,s⟩ := D.costs st p cp dp
  have t : cnt P 0 ≤ (profile p B).directLimit := by
    unfold Profile.directLimit
    rw [profile_total,profile_sum,cell_mass]
    exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨D.internal st,(D.profile_caps p).1⟩,
      by have := D.inside_cap; omega⟩
  have f : cnt P 0+cnt P 1+cnt P 2=P.length := rows weight P
  unfold Together at q
  dsimp only at q
  unfold Budget
  omega

def boundedCells (n : Nat) (f : Cell → Bool) := every n fun m => cells m f

theorem boundedCells_ok {n : Nat} {f : Cell → Bool} (ok : boundedCells n f = true)
    (a : Cell) (le : a.mass ≤ n) : f a = true := cells_ok (every_ok ok le) a rfl

instance (h : Profile) (m : Nat) (e : Int) (w : Cell) : Decidable (Window h m e w) := by
  unfold Window Critical; infer_instance

instance (h : Profile) (m : Nat) (u v : Cell) : Decidable (Together h m u v) := by
  unfold Together; dsimp only; infer_instance

def pairedTest (m : Nat) (h : Profile) :=
  boundedCells (cutoff m h) fun u =>
    if Window h m 1 u then
      boundedCells (cutoff m h) fun v =>
        decide (Window h m 2 v → 0 < u.mass+v.mass → Together h m u v)
    else true

def inScope (h : Profile) := 0 < h.sum.d ∧ h.sum.d ≤ 26 ∧ h.sum.d ≤ h.sum.c ∧
  ¬ Large h.sum.c h.sum.d ∧ 0 < h.total

instance (h : Profile) : Decidable (inScope h) := by unfold inScope Large; infer_instance

def certificate (m : Nat) := profiles m fun h =>
  if inScope h then histOK m h || testBoth m h || pairedTest m h else true

theorem certificate_sound {m : Nat} (ok : certificate m = true) : FiniteCase m := by
  intro h hm dp small ord reg pos a b u v gu gv width
  have x := profiles_ok ok h hm
  have s : inScope h := ⟨dp,small,ord,reg,pos⟩
  simp only [if_pos s,a,b,Bool.false_or] at x
  have y := boundedCells_ok x u gu.1
  rw [if_pos gu] at y
  exact of_decide_eq_true (boundedCells_ok y v gv.1) gv width

end Green24
