module

public import EH25.GeoMarkers
public import EH26.MarkerRetained
public import EH26.ProductChecks

/-! The actual rational marker of the finite cutting theorem can be
used as a triangle of the Cauchy game. The rational hull lemmas of
Extraction.Plane first propagate signs to its vertices. ProductChecks
then gives the conclusions on all real points of the closed triangle. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry Erdos838.Extraction.Plane

abbrev Face := EH25.Geo.Cutting.Marker
abbrev Line := EH25.Geo.Cutting.Line

def corners (U : Face) : Region := fun x => x = U.a ∨ x = U.b ∨ x = U.c

def lift (U : Face) : Triangle := ⟨embed U.a,embed U.b,embed U.c⟩

def constantBand (I : Band) (h : I.lo < I.hi) : Interval :=
  ⟨fun _ => I,Cauchy.const _,Cauchy.const _,(pos_const _).mpr (by grind)⟩

variable {U V W : Face} {p q r : Point} {I : Band} {d : Dir}

theorem inside_lift (h : U.region p) : (lift U).contains (embed p) := by
  intro ε e
  exact ⟨0,fun _ _ => ⟨p,h,by change Near ε p p; unfold Near; grind⟩⟩

theorem corner {x : Pt} (h : x ∈ (lift U).vertices) :
    ∃ p, U.region p ∧ x = embed p := by
  simp only [Triangle.vertices,lift,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.vertex (.inl rfl),rfl⟩
  · exact ⟨_,.vertex (.inr (.inl rfl)),rfl⟩
  · exact ⟨_,.vertex (.inr (.inr rfl)),rfl⟩

theorem left (h : p.x < q.x) : Left (embed p) (embed q) :=
  (pos_const (q.x-p.x)).mpr (by grind)

theorem band (g : I.lo < I.hi) (h : I.contains (slope p q)) :
    (constantBand I g).inside (embed p) (embed q) := by
  unfold Band.contains at h
  exact ⟨(pos_const (slope p q-I.lo)).mpr (by grind),
    (pos_const (I.hi-slope p q)).mpr (by grind)⟩

theorem lift_angle (uv : Horizontal U.region V.region) (vw : Horizontal V.region W.region)
    (h : LineTest U.region V.region W.region d) : VertexTest d (lift U) (lift V) (lift W) := by
  intro x hx y hy z hz
  obtain ⟨p,hp,rfl⟩ := corner hx
  obtain ⟨q,hq,rfl⟩ := corner hy
  obtain ⟨r,hr,rfl⟩ := corner hz
  have pq := uv _ _ hp hq
  have qr := vw _ _ hq hr
  have pos := (turn_iff pq qr d).mp (angle uv vw h _ _ _ hp hq hr)
  exact ⟨left pq,left qr,(pos_const _).mpr pos⟩

theorem lift_left (g : I.lo < I.hi) (lt : ∀ v, U.region v → v.x < p.x)
    (h : BoundaryTest U.region id (fun _ => p) I) :
    ∀ x ∈ (lift U).vertices, (constantBand I g).inside x (embed p) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := corner hx
  apply band
  exact interval (by intro t a b; simp only [lower,mix]; grind)
    (by intro t a b; simp only [upper,mix]; grind) lt h v hv

theorem lift_right (g : I.lo < I.hi) (lt : ∀ v, U.region v → p.x < v.x)
    (h : BoundaryTest U.region (fun _ => p) id I) :
    ∀ x ∈ (lift U).vertices, (constantBand I g).inside (embed p) x := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := corner hx
  apply band
  exact interval (by intro t a b; simp only [lower,mix]; grind)
    (by intro t a b; simp only [upper,mix]; grind) lt h v hv

end EH26.Geo.Words.Game.Marker
