module

public import EH26.ProductTree

/-! Triangle moves as strategies on complete answer words with
nonanticipation. Terminal data may depend on the full play. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt Erdos838.Geometry RealPlane Erdos838.Extraction.Plane

/-- Closed triangle in Cauchy coordinates. Three vertices may coincide.
Membership uses the same rational approximation convention as RealPlane.InHull. -/
structure Triangle where
  a : Pt
  b : Pt
  d : Pt

def Triangle.contains (T : Triangle) (p : Pt) :=
  ∀ ε : Rat, 0 < ε → Eventually fun n => ∃ q,
    Hull (fun x => x = sample n T.a ∨ x = sample n T.b ∨ x = sample n T.d) q ∧
      Near ε (sample n p) q

theorem Triangle.nonempty (T : Triangle) : T.contains T.a := by
  intro ε p
  exact ⟨0,fun n _ => ⟨_,.vertex (.inl rfl),by unfold Near; grind⟩⟩

structure Interval where
  atN : Nat → Band
  left : Cauchy (fun n => (atN n).lo)
  right : Cauchy (fun n => (atN n).hi)
  openGap : Pos (fun n => (atN n).hi - (atN n).lo)

def Interval.inside (I : Interval) (a b : Pt) :=
  Pos (fun n => slope (sample n a) (sample n b) - (I.atN n).lo) ∧
  Pos (fun n => (I.atN n).hi - slope (sample n a) (sample n b))

theorem Interval.test {I : Interval} {a b : Pt} (p : I.inside a b) :
    bandTest I.atN a b := by
  apply (p.1.strict.and p.2.strict).mono
  intro n h
  unfold Band.contains
  grind

def Test (d : Dir) (U V W : Triangle) :=
  ∀ a b c, U.contains a → V.contains b → W.contains c →
    Left a b ∧ Left b c ∧ Sign d a b c

abbrev Moves := Nat → Nat → Triangle

/-- Conditions on one copy, along a play selecting leaf y. Local tests
are made at every reached move before its child is selected. For a mixed
test the earlier selected child contains both present children. -/
structure LegalPlay (a : Code) (q : Tree) (y : Nat) (M : Moves) (p : Pt) (I : Interval) : Prop where
  horizontal : ∀ t, 0 < q t y → ∀ l r, l < r → r ≤ a.last →
    0 < q t l → q t l < q t r → ∀ b d, (M t (q t l)).contains b →
      (M t (q t r)).contains d → Left b d
  three : ∀ t, 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q t l → q t l < q t b → q t b < q t r →
    Test (dir (a.sign l b r)) (M t (q t l)) (M t (q t b)) (M t (q t r))
  mixedLeft : ∀ s t, s < t → 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q s l → q s l < q s b → q s b = q s r → q s y = q s b →
    0 < q t b → q t b < q t r →
    Test (dir (a.sign l b r)) (M s (q s l)) (M t (q t b)) (M t (q t r))
  mixedRight : ∀ s t, s < t → 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q s b → q s b < q s r → q s l = q s b → q s y = q s b →
    0 < q t l → q t l < q t b →
    Test (dir (a.sign l b r)) (M t (q t l)) (M t (q t b)) (M s (q s r))
  own : ∀ t, 0 < q t y → (M t (q t y)).contains p
  leftBand : ∀ t, 0 < q t y → ∀ l < y, 0 < q t l → q t l < q t y →
    ∀ b, (M t (q t l)).contains b → I.inside b p
  rightBand : ∀ t, 0 < q t y → ∀ z, y < z → z ≤ a.last → q t y < q t z →
    ∀ b, (M t (q t z)).contains b → I.inside p b

/-- Nonanticipation is simultaneous over every copy. A leaf fixes the
entire sequence of visited children in its refinement. Word coordinates
outside the specified copies may always be fixed to zero. -/
structure Win (k c : Nat) (A : Nat → Code) where
  arena : Arena k c A
  give : Word → Nat → Moves
  point : Word → Pt
  band : Word → Nat → Interval
  publicMove : ∀ w v, Spells c A w → Spells c A v → ∀ t,
    (∀ r < c, SamePast (arena.tree r) t (key w r) (key v r)) →
    ∀ r < c, give w r t = give v r t
  plays : ∀ w, Spells c A w → ∀ r < c,
    LegalPlay (A r) (arena.tree r) (key w r) (give w r) (point w) (band w r)
  separated : ∀ w, Spells c A w → ∀ r s, r < s → s < c →
    Pos (fun n => ((band w s).atN n).lo - ((band w r).atN n).hi)

/-- Marked families with all choices made before play except for
the public strategy and its terminal outputs. -/
def Marked (u : Family) :=
  ∀ N : Nat, 0 < N → ∃ c : Nat, ∃ A : Nat → Code,
    ((List.range c).map A).Perm (List.replicate N u.types).flatten ∧ Nonempty (Win u.k c A)

end EH26.Geo.Words.Game
