module

public import EH26.ProductBudget

/-! Geometric data read from a marked product. The stage and sign
tests refer only to the letters of a single copy. Markers may be
arbitrary sets of Cauchy points, since no shape property enters the
product bound. Copies are indexed in increasing slope order. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt Erdos838.Geometry RealPlane

def key (w : Word) (r : Nat) := Code.rank (w r)

def Spells (c : Nat) (A : Nat → Code) (w : Word) :=
  ∀ r < c, key w r ≤ (A r).last

abbrev Time := Nat → Nat → Nat → Nat
abbrev Marker := Word → Nat → Nat → Nat → Pt → Prop

/-- A pair of plays has given identical replies before t. The function
T r x y names the decision separating letters x and y in copy r. -/
def Past (c : Nat) (T : Time) (w v : Word) (t : Nat) :=
  ∀ r < c, key w r ≠ key v r → t ≤ T r (key w r) (key v r)

def bandTest (J : Nat → Band) (p q : Pt) :=
  Eventually fun n => (J n).contains (slope (sample n p) (sample n q))

/-- Local conditions on common-history marker moves and terminal data.
For a reached decision its child marker is indexed by any incident
leaf. The triple test at the middle letter combines the three-child
case (equal times) and the passed-sibling cases (unequal times). -/
structure Strategy (c : Nat) (A : Nat → Code) where
  time : Time
  move : Marker
  point : Word → Pt
  bands : Word → Nat → Nat → Band
  symm : ∀ r x y, time r x y = time r y x
  stages : ∀ r < c, ∀ s < c, ∀ x y z t, x < y → y ≤ (A r).last →
    z < t → t ≤ (A s).last → time r x y ≤ time s z t →
    (A s).edge z t ≤ (A r).edge x y
  shared : ∀ w v, Spells c A w → Spells c A v → ∀ t, Past c time w v t →
    ∀ r < c, ∀ x, move w r t x = move v r t x
  own : ∀ w, Spells c A w → ∀ r < c, ∀ x ≤ (A r).last, x ≠ key w r →
    move w r (time r (key w r) x) (key w r) (point w)
  horizontal : ∀ w, Spells c A w → ∀ r < c, ∀ x y, x < y → y ≤ (A r).last →
    key w r = y → ∀ a b, move w r (time r x y) x a → move w r (time r x y) y b → Left a b
  incoming : ∀ w, Spells c A w → ∀ r < c, ∀ x < key w r, ∀ a,
    move w r (time r x (key w r)) x a → bandTest (bands w r) a (point w)
  outgoing : ∀ w, Spells c A w → ∀ r < c, ∀ y, key w r < y → y ≤ (A r).last → ∀ b,
    move w r (time r (key w r) y) y b → bandTest (bands w r) (point w) b
  disjoint : ∀ w, Spells c A w → ∀ r s, r < s → s < c →
    Eventually fun n => (bands w r n).hi < (bands w s n).lo
  triple : ∀ w, Spells c A w → ∀ r < c, ∀ x y z,
    x < y → y < z → z ≤ (A r).last → key w r = y → ∀ a b d,
    move w r (time r x y) x a →
    move w r (max (time r x y) (time r y z)) y b →
    move w r (time r y z) z d → Sign (dir ((A r).sign x y z)) a b d

/-- Equal positive multiplicities only. This is a sufficient projection
of the game, with no entropy, law, chain or count conditions. -/
def Markers (u : Family) :=
  ∀ N : Nat, 0 < N → ∃ c : Nat, ∃ A : Nat → Code,
    ((List.range c).map A).Perm (List.replicate N u.types).flatten ∧ Nonempty (Strategy c A)

variable {c : Nat} {A : Nat → Code} {w v : Word} {r t : Nat}

namespace Strategy
variable (g : Strategy c A)
include g

theorem reverse (h : Past c g.time w v t) : Past c g.time v w t := by
  intro s hs e
  rw [g.symm]
  exact h s hs (Ne.symm e)

theorem left (a : Spells c A w) (b : Spells c A v) (hr : r < c)
    (lt : key w r < key v r) (h : Past c g.time w v (g.time r (key w r) (key v r))) :
    Left (g.point w) (g.point v) ∧
    bandTest (g.bands v r) (g.point w) (g.point v) ∧
    bandTest (g.bands w r) (g.point w) (g.point v) := by
  have l := g.own w a r hr _ (b r hr) (by omega)
  have u := g.own v b r hr _ (a r hr) (by omega)
  rw [g.symm] at u
  have z := g.shared w v a b _ h r hr
  have p := l
  rw [z] at p
  have q := u
  rw [← z] at q
  exact ⟨g.horizontal v b r hr _ _ lt (b r hr) rfl _ _ p u,
    g.incoming v b r hr _ lt _ p,g.outgoing w a r hr _ lt (b r hr) _ q⟩

theorem turn {z : Word} (a : Spells c A w) (b : Spells c A v) (d : Spells c A z)
    (hr : r < c) (lt : key w r < key v r) (gt : key v r < key z r)
    (h : Past c g.time w v (g.time r (key w r) (key v r)))
    (k : Past c g.time v z (g.time r (key v r) (key z r))) :
    Sign (dir ((A r).sign (key w r) (key v r) (key z r))) (g.point w) (g.point v) (g.point z) := by
  have l := g.own w a r hr _ (b r hr) (by omega)
  have u := g.own z d r hr _ (b r hr) (by omega)
  rw [g.shared w v a b _ h r hr] at l
  rw [g.symm,← g.shared v z b d _ k r hr] at u
  apply g.triple v b r hr _ _ _ lt gt (d r hr) rfl _ _ _ l _ u
  rcases Nat.le_total (g.time r (key w r) (key v r)) (g.time r (key v r) (key z r)) with p|p
  · rw [Nat.max_eq_right p]
    exact g.own v b r hr _ (d r hr) (by omega)
  · rw [Nat.max_eq_left p,g.symm]
    exact g.own v b r hr _ (a r hr) (by omega)

end Strategy

end EH26.Geo.Words
