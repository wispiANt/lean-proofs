module

public import Green24.Internal

@[expose] public section

namespace Green24

def partScore (a b c : Cell) (x y : Nat) :=
  let w := Cell.mk x y 0
  primary a b w + primary b c w + primary c a w

def tailScore (a b c : Cell) (m u v : Nat) :=
  kernel a.d b.mass v + kernel b.d c.mass v + kernel c.d a.mass v + H (m-(u+v))

def fastScore (m : Nat) (a b c : Cell) :=
  peak (m-2) fun u =>
    (peak u fun x => partScore a b c x (u-x)) +
    (if u=0 then peak (m-3) fun v => tailScore a b c m u (v+1)
     else peak (m-2-u) fun v => tailScore a b c m u v)

theorem fast_bound {m : Nat} {a b c : Cell} {f : Cell → Nat}
    (ok : 3 ≤ m) (eq : ∀ w, f w=joint a b w + joint b c w + joint c a w) :
    positivePeak m f ≤ fastScore m a b c := by
  apply peak_le
  intro j hj
  have aux (x y : Nat) (xy : x+y ≤ j+1) :
      H (m-(j+1)) + f ⟨x,y,j+1-x-y⟩ ≤ fastScore m a b c := by
    apply Nat.le_trans _ (peak_ok (show x+y ≤ m-2 by omega))
    have h := peak_ok (f := fun z => partScore a b c z (x+y-z)) (show x ≤ x+y by omega)
    rw [show x+y-x=y by omega] at h
    let v := j+1-x-y
    have e : x+y+v=j+1 := by unfold v; omega
    have s : H (m-(j+1)) + f ⟨x,y,j+1-x-y⟩ =
        partScore a b c x y + tailScore a b c m (x+y) v := by
      rw [eq,tailScore,e]
      simp only [joint,partScore,primary,Cell.c,v]
      omega
    rw [s]
    apply Nat.add_le_add h
    split
    · have t := peak_ok (f := fun z => tailScore a b c m (x+y) (z+1)) (show v-1 ≤ m-3 by omega)
      rw [show v-1+1=v by omega] at t
      exact t
    · exact peak_ok (by omega)
  have mx : H (m-(j+1)) ≤ fastScore m a b c := Nat.le_trans (Nat.le_add_right _ _) (aux 0 0 (by omega))
  have q : (peak (j+1) fun x => peak (j+1-x) fun y => f ⟨x,y,j+1-x-y⟩) ≤
      fastScore m a b c - H (m-(j+1)) := by
    apply peak_le
    intro x hx
    apply peak_le
    intro y hy
    have := aux x y (by omega)
    omega
  omega

def quick (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  decide (min (min (H m+1) h.inner) h.rectangles +
    pairPeak m (fastScore m a c b) (fastScore m a b c) ≤ m*m)

theorem quick_sound {m : Nat} (ok : 3 ≤ m) (a b c : Cell) (q : quick m a b c = true) :
    tightTest m ⟨a,b,c⟩ = true := by
  have l := fast_bound (a := a) (b := c) (c := b) (f := (Profile.mk a b c).left)
    ok (by intro w; simp only [Profile.left]; omega)
  have r := fast_bound (a := a) (b := b) (c := c) (f := (Profile.mk a b c).right)
    ok (by intro w; simp only [Profile.right]; omega)
  have t := of_decide_eq_true q
  unfold tightTest
  apply decide_eq_true
  unfold pairPeak at *
  omega

theorem every_mono {n : Nat} {f g : Nat → Bool}
    (h : every n f = true) (le : ∀ i, f i = true → g i = true) : every n g = true := by
  induction n with
  | zero => exact le 0 h
  | succ n ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨le _ a, ih b⟩

def quickBatch (m i j : Nat) :=
  coarseRow i fun a => coarseRow j fun b => coarseRow (m-i-j) fun c =>
    if a.key ≤ b.key ∧ b.key ≤ c.key then
      let h := Profile.mk a b c
      if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
      baseCheck m h || (secondRow a fun x => secondRow b fun y => secondRow c fun z =>
        quick m x y z)
    else true

theorem batch_sound {m i j : Nat} (ok : 3 ≤ m) (q : quickBatch m i j = true) :
    tightBatch m i j = true := by
  unfold quickBatch coarseRow at q
  unfold tightBatch coarseRow
  refine every_mono q fun a => ?_
  refine fun h => every_mono h fun b => ?_
  refine fun h => every_mono h fun c => ?_
  dsimp only [tightRows]
  split
  case isFalse => exact id
  split
  case isTrue => exact id
  intro z
  rcases (Bool.or_eq_true _ _).mp z with h|h
  · exact (Bool.or_eq_true _ _).mpr (.inl h)
  apply (Bool.or_eq_true _ _).mpr
  right
  refine every_mono h fun x hx => every_mono hx fun y hy => every_mono hy fun z hz => ?_
  exact quick_sound ok _ _ _ hz

end Green24
