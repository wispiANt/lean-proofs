module

public import EH26.ProductIntervals

/-! Local geometric tests with at most three vertex choices per
triangle. Membership of the common point remains a closed hull test. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt RealPlane Erdos838.Geometry

def VertexTest (d : Dir) (U V W : Triangle) :=
  ∀ x ∈ U.vertices, ∀ y ∈ V.vertices, ∀ z ∈ W.vertices,
    Left x y ∧ Left y z ∧ Sign d x y z

structure Checks (a : Code) (q : Tree) (y : Nat) (M : Moves) (p : Pt) (I : Interval) : Prop where
  horizontal : ∀ t, 0 < q t y → ∀ l r, l < r → r ≤ a.last →
    0 < q t l → q t l < q t r → ∀ b ∈ (M t (q t l)).vertices,
      ∀ d ∈ (M t (q t r)).vertices, Left b d
  three : ∀ t, 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q t l → q t l < q t b → q t b < q t r →
    VertexTest (dir (a.sign l b r)) (M t (q t l)) (M t (q t b)) (M t (q t r))
  mixedLeft : ∀ s t, s < t → 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q s l → q s l < q s b → q s b = q s r → q s y = q s b →
    0 < q t b → q t b < q t r →
    VertexTest (dir (a.sign l b r)) (M s (q s l)) (M t (q t b)) (M t (q t r))
  mixedRight : ∀ s t, s < t → 0 < q t y → ∀ l b r, l < b → b < r → r ≤ a.last →
    0 < q s b → q s b < q s r → q s l = q s b → q s y = q s b →
    0 < q t l → q t l < q t b →
    VertexTest (dir (a.sign l b r)) (M t (q t l)) (M t (q t b)) (M s (q s r))
  own : ∀ t, 0 < q t y → (M t (q t y)).contains p
  leftBand : ∀ t, 0 < q t y → ∀ l < y, 0 < q t l → q t l < q t y →
    ∀ b ∈ (M t (q t l)).vertices, I.inside b p
  rightBand : ∀ t, 0 < q t y → ∀ z, y < z → z ≤ a.last → q t y < q t z →
    ∀ b ∈ (M t (q t z)).vertices, I.inside p b

theorem checks_iff {a : Code} {q : Tree} {y : Nat} {M : Moves} {p : Pt} {I : Interval}
    (hy : y ≤ a.last) : Checks a q y M p I ↔ LegalPlay a q y M p I := by
  constructor
  · intro h
    have hor (t) (ht : 0 < q t y) (l r) (lr : l < r) (hr : r ≤ a.last)
        (hl : 0 < q t l) (lt : q t l < q t r) (b d : Pt)
        (hb : (M t (q t l)).contains b) (hd : (M t (q t r)).contains d) : Left b d :=
      left_of_vertices (h.horizontal t ht l r lr hr hl lt) hb hd
    refine ⟨hor,?_,?_,?_,h.own,?_,?_⟩
    · intros; apply test_vertices.mpr; apply h.three <;> assumption
    · intros; apply test_vertices.mpr; apply h.mixedLeft <;> assumption
    · intros; apply test_vertices.mpr; apply h.mixedRight <;> assumption
    · intro t ht l ly pl lt b hb
      have v := exterior_left (I:=I) (U:=M t (q t l)) (b:=p)
      exact (v.mpr (fun d hd => ⟨hor t ht l y ly hy pl lt _ _
        (Triangle.vertex hd) (h.own t ht),h.leftBand t ht l ly pl lt d hd⟩) b hb).2
    · intro t ht z yz hz lt b hb
      have v := exterior_right (I:=I) (V:=M t (q t z)) (a:=p)
      exact (v.mpr (fun d hd => ⟨hor t ht y z yz hz ht lt _ _
        (h.own t ht) (Triangle.vertex hd),h.rightBand t ht z yz hz lt d hd⟩) b hb).2
  · intro h
    refine ⟨?_,?_,?_,?_,h.own,?_,?_⟩
    · exact fun t ht l r lr hr pl lt b hb d hd =>
        h.horizontal t ht l r lr hr pl lt b d (Triangle.vertex hb) (Triangle.vertex hd)
    · intro t ht l b r lb br hr pl lt gt
      exact test_vertices.mp (h.three t ht l b r lb br hr pl lt gt)
    · intro s t st ht l b r lb br hr pl lt eq z pb gt
      exact test_vertices.mp (h.mixedLeft s t st ht l b r lb br hr pl lt eq z pb gt)
    · intro s t st ht l b r lb br hr pb gt eq z pl lt
      exact test_vertices.mp (h.mixedRight s t st ht l b r lb br hr pb gt eq z pl lt)
    · exact fun t ht l ly pl lt b hb => h.leftBand t ht l ly pl lt b (Triangle.vertex hb)
    · exact fun t ht z yz hz lt b hb => h.rightBand t ht z yz hz lt b (Triangle.vertex hb)

end EH26.Geo.Words.Game
