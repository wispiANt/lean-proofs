module

public import EH26.GeoNames
public import EH26.RenderHull
public import EH26.SweepScalar

/-! Pointwise arithmetic on rational Cauchy names. Strict inequalities
have a positive margin. No comparison of names by equality is needed. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open Erdos838.Geometry Erdos838.Extraction.Plane RealPlane EH26.Sweep.Scalar

theorem product {a b : Nat → Rat} (ca : Cauchy a) (cb : Cauchy b) :
    Cauchy (fun i => a i * b i) := by
  intro e he
  obtain ⟨M,m,N,h⟩ := ca.bound
  obtain ⟨P,p,L,g⟩ := cb.bound
  have u : 0 < M+P := by grind
  let d := e/(M+P)
  have f : 0 < d := EH25.Geo.div_p he u
  have eq : d*(M+P) = e := Rat.div_mul_cancel (Rat.ne_of_gt u)
  obtain ⟨J,A⟩ := ca d f
  obtain ⟨K,B⟩ := cb d f
  refine ⟨N+L+J+K,?_⟩
  intro i hi j hj
  have t := h i (by omega)
  have s := g j (by omega)
  have x := small_product m t.1 t.2 (show -d < b i-b j by
    have := B j (by omega) i (by omega); grind) (B i (by omega) j (by omega))
  have y := small_product p s.1 s.2 (show -d < a i-a j by
    have := A j (by omega) i (by omega); grind) (A i (by omega) j (by omega))
  grind

abbrev Name := {f : Nat → Rat // Cauchy f}
def const (x : Rat) : Name := ⟨fun _ => x,Cauchy.const _⟩

def ops : Ops Name where
  int i := const i
  add a b := ⟨_,a.property.add b.property⟩
  mul a b := ⟨_,product a.property b.property⟩
  lt a b := Pos (fun n => b.val n - a.val n)

def within (e x : Nat → Rat) :=
  (Pos fun n => e n + x n) ∧ Pos fun n => e n - x n

def delta (a b d p u v : Nat → Rat) (n : Nat) :=
  coord (u n) (v n) (a n) (b n) (d n) - p n

def X (p : Pt) := fun n => (sample n p).x
def Y (p : Pt) := fun n => (sample n p).y

def approx (U : Triangle) (p : Pt) (e u v : Name) :=
  Pos u.val ∧ Pos v.val ∧ (Pos fun n => 1-u.val n-v.val n) ∧
  within e.val (delta (X U.a) (X U.b) (X U.d) (X p) u.val v.val) ∧
  within e.val (delta (Y U.a) (Y U.b) (Y U.d) (Y p) u.val v.val)

def stable (f : Nat → Rat) (i : Nat) (ε : Rat) :=
  ∀ n ≥ i, -ε < f n-f i ∧ f n-f i < ε

theorem steady {f : Nat → Rat} (h : Cauchy f) {ε : Rat} (he : 0 < ε) :
    Eventually (fun i => stable f i ε) := by
  obtain ⟨N,t⟩ := h ε he
  refine ⟨N,fun i hi n hn => ⟨?_,t n (by omega) i hi⟩⟩
  have := t i hi n (by omega)
  grind

private theorem bounded {a b d p e : Nat → Rat} {ε u v : Rat} {i : Nat}
    (ha : stable a i ε) (hb : stable b i ε) (hd : stable d i ε) (hp : stable p i ε)
    (he : 0 < ε) (ee : Eventually (fun n => 8*ε ≤ e n))
    (hu : 0 < u) (hv : 0 < v) (hw : u+v < 1)
    (near : -(ε+ε) < coord u v (a i) (b i) (d i)-p i ∧
      coord u v (a i) (b i) (d i)-p i < ε+ε) :
    within e (delta a b d p (const u).val (const v).val) := by
  have both : Eventually fun n =>
      ε ≤ e n + delta a b d p (const u).val (const v).val n ∧
      ε ≤ e n - delta a b d p (const u).val (const v).val n := by
    obtain ⟨N,h⟩ := ee
    refine ⟨N+i,?_⟩
    intro n hn
    have m := h n (by omega)
    have scale (f : Nat → Rat) (t : stable f i ε) (w : Rat) (l : 0 < w) :
        -(w*ε) ≤ w*(f n-f i) ∧ w*(f n-f i) ≤ w*ε := by
      have k := t n (by omega)
      have A := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt k.1) (Rat.le_of_lt l)
      have B := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt k.2) (Rat.le_of_lt l)
      grind
    have A := scale a ha (1-u-v) (by grind)
    have B := scale b hb u hu
    have D := scale d hd v hv
    have P := hp n (by omega)
    simp only [delta,const,coord] at near ⊢
    grind
  exact ⟨⟨_,he,both.mono (fun _ h => h.1)⟩,⟨_,he,both.mono (fun _ h => h.2)⟩⟩

theorem approximate {U : Triangle} {p : Pt} :
    U.contains p ↔ ∀ e : Name, Pos e.val → ∃ u v : Name, approx U p e u v := by
  constructor
  · intro h e pe
    obtain ⟨D,d,m⟩ := pe
    let ε := D/8
    have he : 0 < ε := EH25.Geo.div_p d (by decide)
    have eq : ε*8 = D := Rat.div_mul_cancel (by decide)
    have me := m.mono (Q:=fun n => 8*ε ≤ e.val n) (fun n t => by grind)
    have st (x : Pt) : Eventually (fun i => stable (X x) i ε ∧ stable (Y x) i ε) :=
      (steady x.cx he).and (steady x.cy he)
    obtain ⟨i,⟨q,hq,t⟩,a,b,c,j⟩ := ((h ε he).and
      ((st U.a).and ((st U.b).and ((st U.d).and (st p))))).some
    obtain ⟨u,v,l,r,w,s⟩ := interior (a:=sample i U.a) (b:=sample i U.b) (d:=sample i U.d) he hq t
    exact ⟨const u,const v,(pos_const _).mpr l,(pos_const _).mpr r,
      (pos_const (1-u-v)).mpr (by grind),
      bounded a.1 b.1 c.1 j.1 he me l r w ⟨s.1,s.2.1⟩,
      bounded a.2 b.2 c.2 j.2 he me l r w s.2.2⟩
  · intro h ε he
    obtain ⟨u,v,l,r,w,⟨ax,bx⟩,ay,by'⟩ := h (const ε) ((pos_const _).mpr he)
    apply (l.strict.and (r.strict.and (w.strict.and ((ax.strict.and bx.strict).and
      (ay.strict.and by'.strict))))).mono
    rintro n ⟨hu,hv,hw,⟨x₁,x₂⟩,y₁,y₂⟩
    refine ⟨_,in_hull (a:=sample n U.a) (b:=sample n U.b) (d:=sample n U.d) hu hv (by grind),?_⟩
    simp only [const,delta,X,Y,Near,bary] at x₁ x₂ y₁ y₂ ⊢
    grind

end EH26.Geo.Words.Game.Render
