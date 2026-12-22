module

public import EH26.GeoConvex
public import EH26.GeoES

/-!
The output side of the splice. Two opposite chains sharing both
endpoints have a convex union, which determines the chains separately.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

def opposite : Dir → Dir
  | .cup => .cap
  | .cap => .cup

structure Boundary (d : Dir) (p q : Point) (xs : List Point) : Prop where
  order : Ordered xs
  first : First xs p
  last : Last xs q
  hom : Homogeneous xs d

variable {xs ys zs : List Point} {p q x : Point} {d : Dir}

theorem Boundary.interior (v : Boundary d p q xs) (h : x ∈ xs) (a : x ≠ p) (b : x ≠ q) :
    0 < signed d p x q :=
  (turn_iff (v.first.2 x h a) (v.last.2 x h b) d).mp
    (v.hom _ v.first.1 _ h _ v.last.1 (v.first.2 x h a) (v.last.2 x h b))

/-- Specialize the supporting slope argument of GeoSupport to control
the sign of the vertical coefficient as well. -/
private theorem support_at (v : Boundary d p q xs) (h : x ∈ xs) :
    ∃ m, Affine (residual d m x) ∧ ∀ y, Others xs x y → 0 < residual d m x y := by
  let L := (xs.filter (fun y => decide (y.x < x.x))).map (fun y => slant d y x)
  let U := (xs.filter (fun y => decide (x.x < y.x))).map (slant d x)
  have lt : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    intro l hl u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_filter,decide_eq_true_eq] at ha hb
    exact slant_lt (v.hom a ha.1 x h b hb.1 ha.2 hb.2)
  obtain ⟨m,lo,hi,_⟩ := EH25.Geo.Separation.gap L U [] lt
  refine ⟨m,?_,?_⟩
  · intro z a b
    cases d <;> simp only [residual,height,mix] <;> grind
  · rintro y ⟨hy,ne⟩
    rcases v.order.compare hy h ne with l|u
    · have w := lo (slant d y x) (List.mem_map.mpr
        ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true l⟩,rfl⟩)
      have := (Rat.div_lt_iff (show 0 < x.x-y.x by grind)).mp w
      unfold residual
      grind
    · have w := hi (slant d x y) (List.mem_map.mpr
        ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true u⟩,rfl⟩)
      have := (Rat.lt_div_iff (show 0 < y.x-x.x by grind)).mp w
      unfold residual
      grind

theorem Boundary.outside (v : Boundary d p q xs) (w : Boundary (opposite d) p q ys)
    (all : ∀ z ∈ zs, z ∈ xs ∨ z ∈ ys) (h : x ∈ xs) : ¬Hull (Others zs x) x := by
  intro bad
  by_cases a : x = p
  · subst x
    have test : ∀ z, Others zs p z → 0 < z.x-p.x := by
      rintro z ⟨m,n⟩
      have lt := (all z m).elim (fun k => v.first.2 z k n) (fun k => w.first.2 z k n)
      grind
    have := positive (f:=fun z => z.x-p.x) (by intro t i j; simp only [mix]; grind) test p bad
    grind
  by_cases b : x = q
  · subst x
    have test : ∀ z, Others zs q z → 0 < q.x-z.x := by
      rintro z ⟨m,n⟩
      have lt := (all z m).elim (fun k => v.last.2 z k n) (fun k => w.last.2 z k n)
      grind
    have := positive (f:=fun z => q.x-z.x) (by intro t i j; simp only [mix]; grind) test q bad
    grind
  obtain ⟨m,f,t⟩ := support_at v h
  have step : ∀ z, Others zs x z → 0 < residual d m x z := by
    rintro z ⟨hz,n⟩
    rcases all z hz with l|r
    · exact t z ⟨l,n⟩
    by_cases e : z = p
    · exact t z ⟨e.symm ▸ v.first.1,n⟩
    by_cases g : z = q
    · exact t z ⟨g.symm ▸ v.last.1,n⟩
    have pz := w.first.2 z r e
    have zq := w.last.2 z r g
    have sign := w.interior r e g
    obtain ⟨u,hu,eq,dt⟩ := bridge (xs:=[p,q]) (by simp) (by simp) pz zq
    have ta := t p ⟨v.first.1,Ne.symm a⟩
    have tb := t q ⟨v.last.1,Ne.symm b⟩
    have tu := positive f (A:=Others [p,q] z) (by
      intro i hi; have hi := hi.1; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; grind) _ hu
    have den : 0 ≤ q.x-p.x := by grind
    cases d <;> simp only [opposite,signed,dt,residual,height,eq] at sign tu ⊢
    · have lt := Rat.lt_of_mul_lt_mul_left (a:=u.y-z.y) (b:=0) (by grind) den
      grind
    · have lt := Rat.lt_of_mul_lt_mul_left (a:=0) (b:=u.y-z.y) (by grind) den
      grind
  have u := positive f step _ bad
  unfold residual at u
  grind

open Classical in
noncomputable def readSide (d : Dir) (p q : Point) (zs : List Point) :=
  zs.filter (fun x => decide (x = p ∨ x = q ∨ 0 < signed d p x q))

theorem Boundary.decode (v : Boundary d p q xs) (w : Boundary (opposite d) p q ys)
    (sub : xs.Sublist zs) (o : Ordered zs) (all : ∀ z ∈ zs, z ∈ xs ∨ z ∈ ys) :
    readSide d p q zs = xs := by
  apply recover sub o.nd
  intro z hz
  simp only [decide_eq_true_eq]
  constructor
  · rintro (rfl|rfl|lt)
    · exact v.first.1
    · exact v.last.1
    rcases all z hz with m|m
    · exact m
    by_cases a : z = p
    · exact a.symm ▸ v.first.1
    by_cases b : z = q
    · exact b.symm ▸ v.last.1
    have t := w.interior m a b
    cases d <;> simp only [opposite,signed] at t lt <;> grind
  · intro m
    by_cases a : z = p
    · exact .inl a
    by_cases b : z = q
    · exact .inr (.inl b)
    exact .inr (.inr (v.interior m a b))

theorem boundary_union (o : Ordered zs) (su : xs.Sublist zs) (sw : ys.Sublist zs)
    (u : Boundary .cup p q xs) (w : Boundary .cap p q ys) :
    ∃ l ∈ convex zs, readSide .cup p q l = xs ∧ readSide .cap p q l = ys := by
  classical
  let l := zs.filter (fun x => decide (x ∈ xs ∨ x ∈ ys))
  have sub : l.Sublist zs := List.filter_sublist
  have ord : Ordered l := List.Pairwise.sublist sub o
  have left : xs ⊆ l := fun x hx => List.mem_filter.mpr ⟨su.subset hx,decide_eq_true (.inl hx)⟩
  have right : ys ⊆ l := fun x hx => List.mem_filter.mpr ⟨sw.subset hx,decide_eq_true (.inr hx)⟩
  have all : ∀ x ∈ l, x ∈ xs ∨ x ∈ ys := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have rev : ∀ x ∈ l, x ∈ ys ∨ x ∈ xs := fun x hx => (all x hx).symm
  refine ⟨l,mem_convex.mpr ⟨sub,?_,?_⟩,u.decode w (ordered_sublist ord u.order left) ord all,
    w.decode u (ordered_sublist ord w.order right) ord rev⟩
  · have m := left u.first.1
    intro e
    simp [e] at m
  · intro x hx
    exact (all x hx).elim (u.outside w all) (w.outside u rev)

end EH26.Geo
