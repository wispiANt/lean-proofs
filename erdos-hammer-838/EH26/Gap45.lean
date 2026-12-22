module

public import EH26.Gap45Compact
public import EH26.Gap45Exterior

/-! One coordinate, two cuts. The projected sign
description is the input. Both the root comparison on
disjoint selections and the re-choosing argument are proved here. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Std Lean.Grind Trajectory EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Finite-support definability over the earlier coordinates, all X
and only those Z before the specified cut. -/
def Supported (d : Data C F) (cut : Index → Prop) (L : F → Prop) :=
  ∀ x, L x → ∃ s : Support, (∀ i ∈ s.zs, cut i) ∧ d.Defines s x

/-- One finite list for all nonempty ordered selections, with the common later
witness quantified after imposing all the unprojected targets. -/
def Projection (d : Data C F) (shapes : List (Shape C)) :=
  ∀ xs : List Index, Increasing xs → xs ≠ [] → ∀ x y,
    (∀ a ∈ shapes, ∀ ys : List Index, ys.Sublist xs → ys.map d.color = a.colors →
      sg (a.atRows d ys x) = sg (a.atRows d ys y)) →
    ((∃ w, ∀ zs : List Index, zs.Sublist xs → d.Target zs x w) ↔
     (∃ w, ∀ zs : List Index, zs.Sublist xs → d.Target zs y w))

/-- Local hypotheses at a pair of cuts. Only the indicated room in the
cut order is used. Real closure supplies finite definitions and closure
under real roots of nonzero polynomials. -/
structure Reviewed (d : Data C F) : Prop where
  paint : Index.painted d.color
  colors : ∀ a, a ∈ d.colors
  after : ∃ J : Window, ∀ i, d.q i → i ≤ J.a
  between : ∃ J : Window, (∀ i, d.p i → i ≤ J.a) ∧ ∀ i, J.In i → d.q i
  nested : ∀ x, d.Lp x → d.Lq x
  supportP : Supported d d.p d.Lp
  supportQ : Supported d d.q d.Lq
  unit : d.Lq (-1) ∧ d.Lq 1
  bounds : -1 < d.y ∧ d.y < 1
  closed : ∀ a : Shape C, ∀ xs, Increasing xs → (∀ i ∈ xs, d.q i) →
    ∀ z ∈ (a.atRows d xs).roots, d.Lq z
  targets : ∀ xs, Increasing xs → d.Target xs d.y d.later
  indiscernible : d.Indiscernible
  projection : ∃ shapes, Projection d shapes
  minimal : d.Minimal

namespace Window

def Sub (K J : Window) := J.a ≤ K.a ∧ K.b ≤ J.b

theorem Sub.trans {K J H : Window} (a : Sub K J) (b : Sub J H) : Sub K H :=
  ⟨le_trans b.1 a.1,le_trans a.2 b.2⟩

theorem Sub.inside {K J : Window} (a : Sub K J) {x} (hx : K.In x) : J.In x :=
  ⟨Preorder.lt_of_le_of_lt a.1 hx.1,Preorder.lt_of_lt_of_le hx.2 a.2⟩

theorem Sub.on {K J : Window} (a : Sub K J) {xs} (h : K.On xs) : J.On xs :=
  ⟨h.1,fun _ m => a.inside (h.2 _ m)⟩

theorem avoid {c : Index → C} (paint : Index.painted c) (J : Window) (xs : List Index) :
    ∃ K, Sub K J ∧ ∀ i ∈ xs, i ≤ K.a ∨ K.b ≤ i := by
  induction xs generalizing J with
  | nil => exact ⟨J,⟨le_refl _,le_refl _⟩,by simp⟩
  | cons i xs ih =>
    obtain ⟨K,sub,side⟩ := ih J
    obtain ⟨z,l,r⟩ := midpoint paint K
    have split : ∃ H, Sub H K ∧ (i ≤ H.a ∨ H.b ≤ i) := by
      rcases IsLinearOrder.le_total i z with u | u
      · exact ⟨⟨z,K.b,r⟩,⟨Preorder.le_of_lt l,le_refl _⟩,.inl u⟩
      · exact ⟨⟨K.a,z,l⟩,⟨le_refl _,Preorder.le_of_lt r⟩,.inr u⟩
    obtain ⟨H,t,p⟩ := split
    refine ⟨H,t.trans sub,List.forall_mem_cons.mpr ⟨p,?_⟩⟩
    exact fun i m => (side i m).imp (fun e => le_trans e t.1) (le_trans t.2)

theorem join {J : Window} {xs ys : List Index} (a : J.On xs) (b : J.On ys)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, x < y) : J.On (xs ++ ys) :=
  ⟨List.pairwise_append.mpr ⟨a.1,b.1,sep⟩,fun i m =>
    (List.mem_append.mp m).elim (a.2 i) (b.2 i)⟩

theorem middle {c : Index → C} (paint : Index.painted c) (J : Window) :
    ∃ K, Sub K J ∧ J.a < K.a ∧ K.b < J.b := by
  obtain ⟨x,l,r⟩ := midpoint paint J
  obtain ⟨y,s,t⟩ := midpoint paint ⟨x,J.b,r⟩
  exact ⟨⟨x,y,s⟩,⟨Preorder.le_of_lt l,Preorder.le_of_lt t⟩,l,t⟩

end Window

namespace Reviewed
variable {d : Data C F} (h : Reviewed d)
include h

theorem full : d.Full := d.augment h.indiscernible

theorem exclude (iv : P.IVT F) {J : Window} {cut : Index → Prop} {L : F → Prop}
    (support : Supported d cut L) (left : ∀ i, cut i → i ≤ J.a)
    {e : F} (mem : L e) (all : d.Projected J e) : False := by
  obtain ⟨s,z,defn⟩ := support e mem
  obtain ⟨K,t,x⟩ := Window.avoid h.paint J s.xs
  have out : s.Outside K := ⟨x,fun i m => le_trans (left i (z i m)) t.1⟩
  exact d.remove iv h.minimal h.paint h.colors out (h.full.same out) defn
    (fun xs hx => all xs (t.on hx))

theorem outside (iv : P.IVT F) : ¬ d.Lq d.y := by
  obtain ⟨J,left⟩ := h.after
  intro mem
  exact h.exclude iv h.supportQ left mem (fun _ hx =>
    ⟨d.later,fun _ m => h.targets _ (hx.sub m).1⟩)

/-- Finite bounds for one shape. The comparison is on two concatenated
copies of its pattern, never on overlapping selections. -/
theorem samples (b : Bool) {J K : Window} (q : ∀ i, J.In i → d.q i)
    (sub : K.Sub J) (l : J.a < K.a) (r : K.b < J.b) (a : Shape C) :
    ∃ zs : List F, (∀ z ∈ zs, d.Lq z) ∧
      ∀ ys, K.On ys → ys.map d.color = a.colors →
        ∀ x ∈ (a.atRows d ys).roots, P.before b x d.y →
          ∃ z ∈ zs, P.before b z d.y ∧ ¬ P.before b z x := by
  obtain ⟨xs,hx,x⟩ := spell h.paint ⟨J.a,K.a,l⟩ a.colors
  obtain ⟨zs,hz,z⟩ := spell h.paint ⟨K.b,J.b,r⟩ a.colors
  have left : J.On xs := Window.Sub.on
    (show Window.Sub ⟨J.a,K.a,l⟩ J from ⟨le_refl _,le_trans (Preorder.le_of_lt K.lt) sub.2⟩) hx
  have right : J.On zs := Window.Sub.on
    (show Window.Sub ⟨K.b,J.b,r⟩ J from ⟨le_trans sub.1 (Preorder.le_of_lt K.lt),le_refl _⟩) hz
  refine ⟨(a.atRows d xs).roots ++ (a.atRows d zs).roots,?_,?_⟩
  · intro v m
    exact (List.mem_append.mp m).elim
      (h.closed a xs left.1 (fun i m => q i (left.2 _ m)) v)
      (h.closed a zs right.1 (fun i m => q i (right.2 _ m)) v)
  intro ys hy y v m t
  have lx := Window.join left (sub.on hy)
    (fun i hi j hj => Preorder.lt_trans (hx.2 i hi).2 (hy.2 j hj).1)
  have rz := Window.join (sub.on hy) right
    (fun i hi j hj => Preorder.lt_trans (hy.2 i hi).2 (hz.2 j hj).1)
  rcases d.disjoint h.full a b J xs ys zs lx rz x y z with dom | dom
  · obtain ⟨w,k,s⟩ := dom v m t
    exact ⟨w,List.mem_append_left _ k,s⟩
  · obtain ⟨w,k,s⟩ := dom v m t
    exact ⟨w,List.mem_append_right _ k,s⟩

omit h in
private theorem raiseBound (b : Bool) {u : F} (m : d.Lq u) (p : P.before b u d.y)
    (xs : List F) (v : ∀ x ∈ xs, d.Lq x) :
    ∃ w, d.Lq w ∧ P.before b w d.y ∧ ∀ e, P.before b w e →
      P.before b u e ∧ ∀ x ∈ xs, P.before b x d.y → P.before b x e := by
  induction xs with
  | nil => exact ⟨u,m,p,fun e he => ⟨he,by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨vx,vs⟩ := List.forall_mem_cons.mp v
    obtain ⟨w,mw,lt,h⟩ := ih vs
    by_cases z : P.before b w x ∧ P.before b x d.y
    · refine ⟨x,vx,z.2,fun e he => ?_⟩
      obtain ⟨a,r⟩ := h e (P.trans z.1 he)
      exact ⟨a,List.forall_mem_cons.mpr ⟨fun _ => he,r⟩⟩
    refine ⟨w,mw,lt,fun e he => ?_⟩
    obtain ⟨a,r⟩ := h e he
    refine ⟨a,List.forall_mem_cons.mpr ⟨fun t => ?_,r⟩⟩
    rcases P.total b x w with k|k|k
    · exact P.trans k he
    · rw [k]; exact he
    · exact False.elim (z ⟨k,t⟩)

theorem uniform (iv : P.IVT F) (b : Bool) {J K : Window}
    (q : ∀ i, J.In i → d.q i) (sub : K.Sub J)
    (l : J.a < K.a) (r : K.b < J.b) (shapes : List (Shape C)) :
    ∃ w, d.Lq w ∧ P.before b w d.y ∧
      ∀ e, P.before b w e → P.before b e d.y →
        ∀ a ∈ shapes, ∀ xs, K.On xs → xs.map d.color = a.colors →
          sg (a.atRows d xs e) = sg (a.atRows d xs d.y) := by
  induction shapes with
  | nil =>
    cases b
    · exact ⟨-1,h.unit.1,h.bounds.1,by simp⟩
    · exact ⟨1,h.unit.2,h.bounds.2,by simp⟩
  | cons a rest ih =>
    obtain ⟨u,mu,pu,hold⟩ := ih
    obtain ⟨zs,m,dom⟩ := h.samples b q sub l r a
    obtain ⟨w,mw,pw,upper⟩ := raiseBound b mu pu zs m
    refine ⟨w,mw,pw,fun e he ey => ?_⟩
    obtain ⟨ue,high⟩ := upper e he
    refine List.forall_mem_cons.mpr ⟨?_,hold e ue ey⟩
    intro xs hx eq
    let p := a.atRows d xs
    by_cases zero : p = 0
    · change sg (p e) = sg (p d.y)
      rw [zero,P.val_zero,P.val_zero]
    have nz : p d.y ≠ 0 := fun t => h.outside iv (h.closed a xs hx.1
      (fun i mi => q i (sub.inside (hx.2 i mi))) d.y ((P.mem p d.y).mpr ⟨zero,t⟩))
    have below (x : F) (root : p x = 0) (lt : P.before b x d.y) : P.before b x e := by
      obtain ⟨z,mz,zy,k⟩ := dom xs hx eq x ((P.mem p x).mpr ⟨zero,root⟩) lt
      have ze := high z mz zy
      rcases P.total b z x with t|t|t
      · exact False.elim (k t)
      · rw [← t]; exact ze
      · exact P.trans t ze
    exact P.const_sign iv (p:=p) ey (fun t => P.irr b e (below e t ey)) nz
      (fun x ex xy t => P.irr b e (P.trans ex (below x t xy)))

theorem oneSide (iv : P.IVT F) (b : Bool) :
    ∃ w, d.Lq w ∧ P.before b w d.y ∧
      ∀ e, d.Lp e → P.before b w e → P.before b e d.y → False := by
  obtain ⟨J,p,q⟩ := h.between
  obtain ⟨K,sub,l,r⟩ := Window.middle h.paint J
  obtain ⟨shapes,project⟩ := h.projection
  obtain ⟨w,mw,pw,sign⟩ := h.uniform iv b q sub l r shapes
  refine ⟨w,mw,pw,fun e mem we ey => ?_⟩
  apply h.exclude iv (J:=K) h.supportP (fun i m => le_trans (p i m) sub.1) mem
  have nonempty (xs : List Index) (hx : K.On xs) (ne : xs ≠ []) :
      ∃ w, ∀ zs : List Index, zs.Sublist xs → d.Target zs e w :=
    (project xs hx.1 ne e d.y
      (fun a ma ys sy => sign e we ey a ma ys (hx.sub sy))).mpr
        ⟨d.later,fun zs sy => h.targets zs (hx.sub sy).1⟩
  intro xs hx
  by_cases ne : xs ≠ []
  · exact nonempty xs hx ne
  have eq : xs = [] := Classical.byContradiction ne
  subst xs
  obtain ⟨i,hi⟩ := midpoint h.paint K
  obtain ⟨w,hw⟩ := nonempty [i] ⟨by simp [Increasing],by simpa using hi⟩ (by simp)
  exact ⟨w,fun zs sy => hw zs (sy.trans (List.nil_sublist _))⟩

end Reviewed

/-- Neither endpoint need be extremal in the old cut. -/
theorem ii4 (iv : P.IVT F) (d : Data C F) (h : Reviewed d) :
    (¬ d.Lq d.y) ∧ ∃ l u, d.Lq l ∧ d.Lq u ∧ l < d.y ∧ d.y < u ∧
      ∀ z, d.Lp z → l < z → z < u → False := by
  obtain ⟨l,ml,ly,lo⟩ := h.oneSide iv false
  obtain ⟨u,mu,yu,hi⟩ := h.oneSide iv true
  refine ⟨h.outside iv,l,u,ml,mu,ly,yu,?_⟩
  intro z mz lz zu
  rcases LinearOrder.trichotomy z d.y with zy|eq|yz
  · exact lo z mz lz zy
  · exact h.outside iv (eq ▸ h.nested _ mz)
  · exact hi z mz zu yz

end EH26.Frame.Gap45
