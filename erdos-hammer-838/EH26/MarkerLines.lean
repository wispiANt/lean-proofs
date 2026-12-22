module

public import EH26.MarkerFaces

/-! The three families of forbidden lines in Geometry, using
precisely the incidence event charged by EH25.Geo.Cutting.markers.
Repeated vertices are allowed within each marker. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry Erdos838.Extraction.Plane

def Miss (U : Face) (f : Line) := ¬∃ p, U.region p ∧ f.val p = 0

def vertical (p : Point) : Line := ⟨1,0,-p.x,.inl (by decide)⟩

def through (p q : Point) (lt : p.x < q.x) : Line :=
  ⟨p.y-q.y,q.x-p.x,p.x*q.y-p.y*q.x,.inr (by grind)⟩

def endpoint (p : Point) (t : Rat) : Line :=
  ⟨-t,1,t*p.x-p.y,.inr (by decide)⟩

def ClearPair (U V : Face) :=
  (∀ q, corners V q → Miss U (vertical q)) ∧
  (∀ p, corners U p → Miss V (vertical p))

def ClearTriple (U V W : Face) :=
  (∀ q r, corners V q → corners W r → ∀ lt, Miss U (through q r lt)) ∧
  (∀ p r, corners U p → corners W r → ∀ lt, Miss V (through p r lt)) ∧
  (∀ p q, corners U p → corners V q → ∀ lt, Miss W (through p q lt))

def ClearBand (V : Face) (p : Point) (I : Band) :=
  Miss V (endpoint p I.lo) ∧ Miss V (endpoint p I.hi)

variable {U V W : Face} {p q r : Point} {I : Band} {d : Dir}

theorem ClearPair.horizontal (h : ClearPair U V) (hp : U.region p) (hq : V.region q)
    (lt : p.x < q.x) : Horizontal U.region V.region := by
  apply ordered
  refine ⟨corners U,corners V,rfl,rfl,?_,?_,p,q,hp,hq,lt⟩
  · intro b hb a ha e
    apply h.1 _ hb
    exact ⟨a,ha,by unfold EH25.Geo.Cutting.Line.val vertical; dsimp only; grind⟩
  · intro a ha b hb e
    apply h.2 _ ha
    exact ⟨b,hb,by unfold EH25.Geo.Cutting.Line.val vertical; dsimp only; grind⟩

private theorem line_zero {a b c : Point} (lt : a.x < b.x)
    (h : det a b c = 0) : (through a b lt).val c = 0 := by
  unfold EH25.Geo.Cutting.Line.val through
  dsimp only
  unfold det at h
  grind

private theorem det_zero {a b c : Point} (h : signed d a b c = 0) : det a b c = 0 := by
  cases d <;> simp only [signed] at h <;> grind

theorem ClearTriple.angle (h : ClearTriple U V W)
    (uv : Horizontal U.region V.region) (vw : Horizontal V.region W.region)
    (hp : U.region p) (hq : V.region q) (hr : W.region r)
    (turn : Turns d (slope p q) (slope q r)) :
    VertexTest d (lift U) (lift V) (lift W) := by
  apply lift_angle uv vw
  refine ⟨corners U,corners V,corners W,rfl,rfl,rfl,?_,?_,?_,p,q,r,hp,hq,hr,turn⟩
  · intro b c hb hc a ha e
    apply h.1 b c hb hc (vw _ _ (.vertex hb) (.vertex hc))
    refine ⟨a,ha,line_zero _ ?_⟩
    have z := det_zero e
    unfold det at z ⊢
    grind
  · intro a c ha hc b hb e
    have lt : a.x < c.x := by
      have := uv _ _ (.vertex ha) hq
      have := vw _ _ hq (.vertex hc)
      grind
    apply h.2.1 a c ha hc lt
    refine ⟨b,hb,line_zero _ ?_⟩
    have z := det_zero e
    unfold det at z ⊢
    grind
  · intro a b ha hb c hc e
    apply h.2.2 a b ha hb (uv _ _ (.vertex ha) (.vertex hb))
    exact ⟨c,hc,line_zero _ (det_zero e)⟩

private theorem end_zero {v : Point} {s : Rat}
    (h : v.y-p.y = s*(v.x-p.x)) : (endpoint p s).val v = 0 := by
  unfold EH25.Geo.Cutting.Line.val endpoint
  dsimp only
  grind

theorem ClearBand.incoming (h : ClearBand V p I) (hq : V.region q) (b : I.contains (slope q p)) :
    BoundaryTest V.region id (fun _ => p) I := by
  refine ⟨corners V,rfl,?_,?_,q,hq,b⟩
  · intro v hv z
    change lower v p I = 0 at z
    unfold lower at z
    exact h.1 ⟨v,hv,end_zero (by grind)⟩
  · intro v hv z
    change upper v p I = 0 at z
    unfold upper at z
    exact h.2 ⟨v,hv,end_zero (by grind)⟩

theorem ClearBand.outgoing (h : ClearBand V p I) (hq : V.region q) (b : I.contains (slope p q)) :
    BoundaryTest V.region (fun _ => p) id I := by
  refine ⟨corners V,rfl,?_,?_,q,hq,b⟩
  · intro v hv z
    change lower p v I = 0 at z
    unfold lower at z
    exact h.1 ⟨v,hv,end_zero (by grind)⟩
  · intro v hv z
    change upper p v I = 0 at z
    unfold upper at z
    exact h.2 ⟨v,hv,end_zero (by grind)⟩

end EH26.Geo.Words.Game.Marker
