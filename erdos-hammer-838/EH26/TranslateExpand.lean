module

public import EH26.AssembleBack
public import EH26.AssemblePerm
public import EH26.TranslateDelay

/-! Place each saved offer at its global time, using no additional
information about the chosen word. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n c : Nat} {A : Nat → EH25.Opt.Code} {r : Board u}

def leaves (d : Ranking u n c A) (w : Word) : Leaves u :=
  fun x => key w (d.rank x)

theorem fits (d : Ranking u n c A) {w : Word} (h : Spells c A w) :
    Fits n (leaves d w) := by
  intro x hx
  have p := h _ (d.inside x hx)
  rw [d.code x hx] at p
  exact p

def unpaint (z : Move u R) (x : Nat) : Triangle :=
  triangle (fun j => chooseName (z (ix _ (Nat.succ_pos _) x) j))

theorem unpaint_read (s : Saved u R) (d : Slot u) (j : Fin (width u)) :
    unpaint (s (d,j)) = decodeMove s d j := by
  funext i
  simp only [decodeMove,readMoves,ix_val,unpaint]

def scheduled (time : Visit u → Nat) (s : ArchiveR u) (k t : Nat) (d : Ranking u n c A) :
    Nat → Triangle := by
  classical
  let p := decodePoint (fun _ => 0)
  exact if h : ∃ x : Visit u, x.1 < n ∧ time x = t ∧ d.rank (place x) = k then
    unpaint (s h.choose.1 h.choose.2) else fun _ => ⟨p,p,p⟩

def intervals (d : Ranking u n c A) (v : Nat → Bands u R) (k : Nat) : Interval := by
  classical
  exact if h : ∃ x, x.1 < n ∧ d.rank x = k then decodeI (v h.choose.1 h.choose.2)
    else Render.fallback

theorem intervals_read (d : Ranking u n c A) (v : Nat → Bands u R)
    (x : Place u) (hx : x.1 < n) :
    intervals d v (d.rank x) = decodeI (v x.1 x.2) := by
  have h : ∃ y, y.1 < n ∧ d.rank y = d.rank x := ⟨x,hx,rfl⟩
  rw [intervals,dif_pos h,d.inj _ _ h.choose_spec.1 hx h.choose_spec.2]

theorem realize (d : Ranking u n c A) (h : Orders (precedence u) n r)
    (m : ∀ i, i < n → r.label i ∈ labels u)
    (sl : ∀ x y, x.1 < n → y.1 < n → (rawRel r.sl x y ↔ d.rank x < d.rank y))
    (g : StrategyR r n) : Nonempty (Win u.k c A) := by
  classical
  obtain ⟨a,time,ord,read,live⟩ := expand_arena d h m
  obtain ⟨f,causal,ok⟩ := g
  have inj (x y : Visit u) (hx : x.1 < n) (hy : y.1 < n) (e : time x = time y) : x = y := by
    rcases h.chron.total x y hx hy with l|l|l
    · exact l
    · have := (ord _ _ hx hy).mp l; omega
    · have := (ord _ _ hy hx).mp l; omega
  have readM (s : ArchiveR u) (x : Visit u) (hx : x.1 < n) :
      scheduled time s (d.rank (place x)) (time x) d = unpaint (s x.1 x.2) := by
    have p : ∃ y : Visit u, y.1 < n ∧ time y = time x ∧ d.rank (place y) = d.rank (place x) :=
      ⟨x,hx,rfl,rfl⟩
    rw [scheduled,dif_pos p,inj _ _ p.choose_spec.1 hx p.choose_spec.2.1]
  have witnesses (w : Word) : ∃ p : Point2 R, ∃ v : Nat → Bands u R, Spells c A w →
      (∀ x : Place u, x.1 < n → v x.1 x.2 0 < v x.1 x.2 1) ∧
      (∀ x : Place u, x.1 < n →
        accepts x.2 (r.label x.1 x.2) (leaves d w x) (f (leaves d w) x.1) p (v x.1)) ∧
      ∀ x y : Place u, x.1 < n → y.1 < n → rawRel r.sl x y → v x.1 x.2 1 < v y.1 y.2 0 := by
    by_cases hw : Spells c A w
    · obtain ⟨p,v,k⟩ := ok _ (fits d hw)
      exact ⟨p,v,fun _ => k⟩
    · exact ⟨fun _ => 0,fun _ _ _ => 0,fun e => False.elim (hw e)⟩
  let p := fun w => (witnesses w).choose
  let v := fun w => (witnesses w).choose_spec.choose
  refine ⟨⟨a,fun w k t => scheduled time (f (leaves d w)) k t d,
    fun w => decodePoint (p w),fun w => intervals d (v w),?_,?_,?_⟩⟩
  · intro w z hw hz t hist k _
    dsimp only [scheduled]
    split
    next q =>
      apply congrArg unpaint
      apply causal _ _ (fits d hw) (fits d hz) _ q.choose_spec.1
      intro y hy lt
      have l := (ord _ _ hy q.choose_spec.1).mp lt
      rw [q.choose_spec.2.1] at l
      have eq := hist _ (d.inside (place y) hy) _ l
      rw [show a.tree (d.rank (place y)) (time y) = _ from read (place y) hy y.2.2] at eq
      exact eq
    · rfl
  · intro w hw k hk
    obtain ⟨x,hx,rfl⟩ := d.sur _ hk
    obtain ⟨hv,hp,_⟩ := (witnesses w).choose_spec.choose_spec hw
    rw [intervals_read _ _ _ hx]
    have loc := decode _ _ _ _ _ _ (hv x hx) (fits d hw x hx) (hp x hx)
    have l := live x hx
    rw [d.code x hx] at l ⊢
    refine play_delayed loc (fits d hw x hx) (fun j => time (x.1,x.2,j)) ?_
      (read x hx) ?_ l
    · intro i j lt
      apply (ord _ _ hx hx).mp
      exact h.force _ _ hx hx (decide_eq_true (.inr ⟨by simp,rfl,lt⟩))
    · intro j
      exact (readM _ (x.1,x.2,j) hx).trans (unpaint_read _ _ _)
  · intro w hw i j lt hj
    obtain ⟨x,hx,rfl⟩ := d.sur i (Nat.lt_trans lt hj)
    obtain ⟨y,hy,rfl⟩ := d.sur j hj
    obtain ⟨hv,_,e⟩ := (witnesses w).choose_spec.choose_spec hw
    simp only [intervals_read _ _ _ hx,intervals_read _ _ _ hy]
    exact separated (hv x hx) (hv y hy) (e x y hx hy ((sl x y hx hy).mpr lt))

theorem of_marked (a : (spec u).marked) : Marked u := by
  intro n hn
  obtain ⟨r,win⟩ := a n hn
  obtain ⟨c,A,p,d,sl⟩ := perm_of_order win.2.1.sl
  exact ⟨c,A,p,realize d win.2.1 win.1 sl (strategy_of win)⟩

end EH26.Geo.Words.Game.Translate
