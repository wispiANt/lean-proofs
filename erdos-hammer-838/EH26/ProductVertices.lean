module

public import EH26.ProductCompact

/-! Vertex checks suffice even with the approximate closed-hull
definition of triangle membership. Work with a positive margin for
an affine family with Cauchy linear coefficients. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open Erdos838.Geometry RealPlane Erdos838.Extraction.Plane

def Triangle.vertices (U : Triangle) := [U.a,U.b,U.d]

variable {U V W : Triangle} {a b c : Pt}

theorem Triangle.vertex (h : a ∈ U.vertices) : U.contains a := by
  intro ε p
  refine ⟨0,fun n _ => ⟨sample n a,.vertex ?_,by unfold Near; grind⟩⟩
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp

/-- A common margin over the vertices survives at every member. -/
theorem extend {f : Nat → Point → Rat} {X Y : Nat → Rat}
    (cx : Cauchy X) (cy : Cauchy Y)
    (aff : ∀ n p q, f n q - f n p = X n * (q.x - p.x) + Y n * (q.y - p.y))
    (h : ∀ a ∈ U.vertices, Pos fun n => f n (sample n a)) (ha : U.contains a) :
    Pos (fun n => f n (sample n a)) := by
  obtain ⟨δ,p,m⟩ := uniform U.vertices (fun a n => f n (sample n a)) (fun _ => True)
    (fun a h' _ => h a h')
  obtain ⟨M,x,r⟩ := cx.bound
  obtain ⟨N,y,s⟩ := cy.bound
  have den : 0 < 3*(M+N) := by grind
  let ε := δ/(3*(M+N))
  have pe : 0 < ε := EH25.Geo.div_p p den
  have eq : ε*(3*(M+N)) = δ := Rat.div_mul_cancel (Rat.ne_of_gt den)
  have mid : δ/2*2 = δ := Rat.div_mul_cancel (by decide)
  refine ⟨δ/2,by grind,(((ha _ pe).and m).and (r.and s)).mono ?_⟩
  rintro n ⟨⟨⟨q,hq,near⟩,b⟩,⟨l,u⟩,v,z⟩
  have bound (p : Point) (t : Hull (fun j => j = sample n U.a ∨ j = sample n U.b ∨
      j = sample n U.d) p) : δ ≤ f n p := by
    induction t with
    | vertex h =>
      rcases h with rfl|rfl|rfl <;> apply b _ (by simp [Triangle.vertices]) trivial
    | @join p q t _ _ lo hi ip iq =>
      have e := aff n p (mix t p q)
      have h := aff n p q
      have m := congrArg (t * ·) h
      have w := Rat.mul_le_mul_of_nonneg_left ip (show 0 ≤ 1-t by grind)
      have j := Rat.mul_le_mul_of_nonneg_left iq (Rat.le_of_lt lo)
      simp only [mix] at e ⊢
      grind
  have d := bound q hq
  have i := small_product x l u near.1 near.2.1
  have j := small_product y v z near.2.2.1 near.2.2.2
  have a' := aff n (sample n a) q
  grind

theorem left_of_vertices (h : ∀ x ∈ U.vertices, ∀ y ∈ V.vertices, Left x y)
    (ha : U.contains a) (hb : V.contains b) : Left a b := by
  apply extend (f:=fun n x => (sample n b).x - x.x) (Cauchy.const (-1)) (Cauchy.const 0)
    (by intros; grind) _ ha
  intro x hx
  exact extend (f:=fun n y => y.x - (sample n x).x) (Cauchy.const 1) (Cauchy.const 0)
    (by intros; grind) (h x hx) hb

private theorem sign_first {d : Dir} (h : ∀ x ∈ U.vertices, Sign d x b c)
    (ha : U.contains a) : Sign d a b c := by
  cases d with
  | cup =>
    exact extend (f:=fun n p => signed .cup p (sample n b) (sample n c))
      (b.cy.sub c.cy) (c.cx.sub b.cx)
      (by intros; simp only [sample,signed,det]; grind) h ha
  | cap =>
    exact extend (f:=fun n p => signed .cap p (sample n b) (sample n c))
      (c.cy.sub b.cy) (b.cx.sub c.cx)
      (by intros; simp only [sample,signed,det]; grind) h ha

private theorem sign_second {d : Dir} (h : ∀ y ∈ V.vertices, Sign d a y c)
    (hb : V.contains b) : Sign d a b c := by
  cases d with
  | cup =>
    exact extend (f:=fun n p => signed .cup (sample n a) p (sample n c))
      (c.cy.sub a.cy) (a.cx.sub c.cx)
      (by intros; simp only [sample,signed,det]; grind) h hb
  | cap =>
    exact extend (f:=fun n p => signed .cap (sample n a) p (sample n c))
      (a.cy.sub c.cy) (c.cx.sub a.cx)
      (by intros; simp only [sample,signed,det]; grind) h hb

private theorem sign_third {d : Dir} (h : ∀ z ∈ W.vertices, Sign d a b z)
    (hc : W.contains c) : Sign d a b c := by
  cases d with
  | cup =>
    exact extend (f:=fun n p => signed .cup (sample n a) (sample n b) p)
      (a.cy.sub b.cy) (b.cx.sub a.cx)
      (by intros; simp only [sample,signed,det]; grind) h hc
  | cap =>
    exact extend (f:=fun n p => signed .cap (sample n a) (sample n b) p)
      (b.cy.sub a.cy) (a.cx.sub b.cx)
      (by intros; simp only [sample,signed,det]; grind) h hc

theorem test_vertices {d : Dir} : Test d U V W ↔
    ∀ x ∈ U.vertices, ∀ y ∈ V.vertices, ∀ z ∈ W.vertices,
      Left x y ∧ Left y z ∧ Sign d x y z := by
  constructor
  · exact fun h x hx y hy z hz => h x y z (Triangle.vertex hx) (Triangle.vertex hy) (Triangle.vertex hz)
  · intro h x y z hx hy hz
    refine ⟨left_of_vertices (fun i hi j hj => (h i hi j hj _ (List.mem_cons_self ..)).1) hx hy,
      left_of_vertices (fun i hi j hj => (h _ (List.mem_cons_self ..) i hi j hj).2.1) hy hz,?_⟩
    exact sign_first (fun i hi => sign_second (fun j hj =>
      sign_third (fun l hl => (h i hi j hj l hl).2.2) hz) hy) hx

end EH26.Geo.Words.Game
