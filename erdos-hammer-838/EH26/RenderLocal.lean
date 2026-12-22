module

public import EH26.RenderVertices

/-! All seven families of geometric constraints for one play at one
copy. A passed sibling uses the earlier offer at its actual time. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

def range (n : Nat) := Form.all (List.range n)

def triples (n : Nat) (f : Nat → Nat → Nat → Form) :=
  range (n+1) fun r => range r fun b => range b fun l => f l b r

theorem triples_iff (ρ : Env Name) (n : Nat) (f : Nat → Nat → Nat → Form) :
    (triples n f).eval ρ ↔
      ∀ l b r, l < b → b < r → r ≤ n → (f l b r).eval ρ := by
  simp only [triples,range,Form.all_iff,List.mem_range,Nat.lt_succ_iff]
  exact ⟨fun h l b r i j k => h r k b j l i,fun h r k b j l i => h l b r i j k⟩

abbrev Offers := Nat → Nat → Tri Term

def roundTest (a : Code) (q : Tree) (y : Nat) (M : Offers) (p z : XY Term) (t : Nat) :=
  let use := fun s x => M s (q s x)
  let hor := range (a.last+1) fun r => range r fun l =>
    Form.guard (0 < q t l ∧ q t l < q t r) (horizontal (use t l) (use t r))
  let three := triples a.last fun l b r =>
    Form.guard (0 < q t l ∧ q t l < q t b ∧ q t b < q t r)
      (triple (dir (a.sign l b r)) (use t l) (use t b) (use t r))
  let ml := range t fun s => triples a.last fun l b r =>
    Form.guard (0 < q s l ∧ q s l < q s b ∧ q s b = q s r ∧ q s y = q s b ∧
      0 < q t b ∧ q t b < q t r)
      (triple (dir (a.sign l b r)) (use s l) (use t b) (use t r))
  let mr := range t fun s => triples a.last fun l b r =>
    Form.guard (0 < q s b ∧ q s b < q s r ∧ q s l = q s b ∧ q s y = q s b ∧
      0 < q t l ∧ q t l < q t b)
      (triple (dir (a.sign l b r)) (use t l) (use t b) (use s r))
  let own := inside (use t y) p
  let lb := range y fun l =>
    Form.guard (0 < q t l ∧ q t l < q t y) (every (use t l) fun b => slopeTest z b p)
  let rb := range (a.last+1) fun r =>
    Form.guard (y < r ∧ q t y < q t r) (every (use t r) fun b => slopeTest z p b)
  Form.both hor (.both three (.both ml (.both mr (.both own (.both lb rb)))))

def localTest (stop : Nat) (a : Code) (q : Tree) (y : Nat) (M : Offers) (p z : XY Term) :=
  range stop fun t => Form.guard (0 < q t y) (roundTest a q y M p z t)

def atMoves (ρ : Env Name) (M : Offers) : Moves :=
  fun t x => tri (atTri ρ (M t x))

theorem local_iff (ρ : Env Name) (stop : Nat) (a : Code) (q : Tree) (y : Nat)
    (M : Offers) (p z : XY Term) (I : Interval) (h : atXY ρ z = endpoints I)
    (hy : y ≤ a.last) (ht : ∀ t, 0 < q t y → t < stop) :
    (localTest stop a q y M p z).eval ρ ↔
      LegalPlay a q y (atMoves ρ M) (pt (atXY ρ p)) I := by
  simp only [localTest,range,Form.all_iff,List.mem_range,Form.guard_iff,roundTest,
    Form.both_iff,triples_iff,Nat.lt_succ_iff,horizontal_iff,triple_iff,inside_iff,
    before_iff ρ z p _ I h,after_iff ρ z p _ I h,and_imp]
  constructor
  · intro w
    apply (checks_iff hy).mp
    constructor
    · exact fun t v l r lr hr => (w t (ht t v) v).1 r hr l lr
    · exact fun t v => (w t (ht t v) v).2.1
    · exact fun s t st v => (w t (ht t v) v).2.2.1 s st
    · exact fun s t st v => (w t (ht t v) v).2.2.2.1 s st
    · exact fun t v => (w t (ht t v) v).2.2.2.2.1
    · exact fun t v l ly pl lt b hb => ((w t (ht t v) v).2.2.2.2.2.1 l ly pl lt b hb).2
    · exact fun t v r yr hr gt b hb => ((w t (ht t v) v).2.2.2.2.2.2 r hr yr gt b hb).2
  · intro w t _ v
    have chk := (checks_iff hy).mpr w
    refine ⟨fun r hr l lr => chk.horizontal t v l r lr hr,chk.three t v,
      fun s st => chk.mixedLeft s t st v,fun s st => chk.mixedRight s t st v,
      chk.own t v,?_,?_⟩
    · intro l ly pl lt b hb
      exact ⟨w.horizontal t v l y ly hy pl lt b _ (Triangle.vertex hb) (w.own t v),
        chk.leftBand t v l ly pl lt b hb⟩
    · intro r hr yr gt b hb
      exact ⟨w.horizontal t v y r yr hr v gt _ b (w.own t v) (Triangle.vertex hb),
        chk.rightBand t v r yr hr gt b hb⟩

end EH26.Geo.Words.Game.Render
