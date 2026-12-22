module

public import EH26.Det48Growth
public import EH26.Det48Span

/-! Use increasing samples of the same color throughout. Only
signs of minors and integer comparisons on increasing patterns are used. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {P I F : Type} [LT P] [LT I] {n d : Nat}

structure Exterior (f : I → P) (d : Nat) (L R : List P) : Prop where
  left : L.length = d
  right : R.length = d-1
  inc : L.Pairwise (· < ·)
  inc' : R.Pairwise (· < ·)
  separated : ∀ x ∈ L, ∀ y ∈ R, x < y
  before : ∀ x ∈ L, ∀ i, x < f i
  after : ∀ y ∈ R, ∀ i, f i < y

theorem Exterior.join {f : I → P} {L R : List P} (h : Exterior f d L R)
    (m : ∀ x y, x < y → f x < f y) (a b : Nat) (xs : List I)
    (inc : xs.Pairwise (· < ·)) :
    ((L.take a) ++ (xs.map f ++ R.drop b)).Pairwise (· < ·) := by
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_map]
  refine ⟨h.inc.take,⟨inc.imp (fun xy => m _ _ xy),h.inc'.drop,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h.after _ (List.mem_of_mem_drop hy) i
  intro x hx y hy
  have mem := List.mem_of_mem_take hx
  rcases List.mem_append.mp hy with t | t
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact h.before _ mem i
  exact h.separated _ mem _ (List.mem_of_mem_drop t)

variable [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- A polynomial comparison on a pattern with a fixed prefix, four
consecutive marked places and a fixed suffix. The two quadruples may overlap. -/
def SameCross (V : P → Col F n) : Prop :=
  ∀ rows (t : F), t = 1 ∨ t = -1 → ∀ A B : List P,
    A.length + 2 + B.length = List.length rows →
    ∀ l x y r a b c e : P, (A ++ l::x::y::r::B).Pairwise (· < ·) →
      (A ++ a::b::c::e::B).Pairwise (· < ·) → ∀ k : Nat,
      let M := bracket rows t (A.map V) (B.map V)
      M (V l) (V y) * M (V x) (V r) ≤ k • (M (V l) (V x) * M (V y) (V r)) →
      M (V a) (V c) * M (V b) (V e) ≤ k • (M (V a) (V b) * M (V c) (V e))

variable [LE I] [LawfulOrderLT I] [IsLinearOrder I]
variable {V : P → Col F n} {rows : List (Fin n)} {sgn : F}
    {f : I → P} {L R : List P}

omit [LT I] [LE I] [LawfulOrderLT I] [IsLinearOrder I] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Rank.diag (h : Rank V rows sgn) (ext : Exterior f rows.length L R)
    (i : Fin rows.length) :
    0 < coord rows sgn (L.map V) (R.map V)
      ((L.map V).get ⟨i.val,by simp [ext.left]⟩) i.val := by
  have l := ext.left
  have r := ext.right
  have len : i.val < L.length := by omega
  have inc : (L.take (i.val+1) ++ R.drop i.val).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨ext.inc.take,ext.inc'.drop,fun x hx y hy =>
      ext.separated _ (List.mem_of_mem_take hx) _ (List.mem_of_mem_drop hy)⟩
  have p := h.positive _ (by simp; omega) inc
  rw [List.take_succ_eq_append_getElem len] at p
  simpa only [List.append_assoc,List.singleton_append,List.map_append,List.map_take,
      List.map_cons,List.map_drop,List.get_eq_getElem,List.getElem_map,coord] using p

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Rank.data (h : Rank V rows sgn) (ext : Exterior f rows.length L R)
    (m : ∀ x y, x < y → f x < f y) (cross : SameCross V) :
    Data rows sgn (L.map V) (R.map V) rows.length (fun i => V (f i)) := by
  have l := ext.left
  have r := ext.right
  refine ⟨by simp [l],by simp [r],h.diag ext,?_,?_,?_⟩
  · intro x i hi
    have inc := ext.join m i i [x] (by simp)
    have p := h.positive _ (by simp; omega) inc
    simpa only [List.map_cons,List.map_nil,List.singleton_append,List.map_append,List.map_take,
      List.map_drop,coord] using p
  · intro i hi x y xy
    have inc := ext.join m i (i+1) [x,y] (by simp [xy])
    have p := h.positive _ (by simp; omega) inc
    simpa only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.map_append,
      List.map_take,List.map_drop,adjacent,bracket] using p
  intro i hi x y xy k bound a b c e ab bc ce
  have hl : i < L.length := by omega
  have hr : i < R.length := by omega
  have src := ext.join m (i+1) i [x,y] (by simp [xy])
  rw [List.take_succ_eq_append_getElem hl,List.drop_eq_getElem_cons hr] at src
  have dst := ext.join m i (i+1) [a,b,c,e] (by
    simp [ab,bc,ce,Preorder.lt_trans ab bc,Preorder.lt_trans bc ce,
      Preorder.lt_trans ab (Preorder.lt_trans bc ce)])
  simp only [List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append] at src dst
  have step := cross rows sgn h.sign (L.take i) (R.drop (i+1)) (by simp; omega)
    _ _ _ _ _ _ _ _ src dst k
  rw [coord_right _ _ _ _ i (by simp; omega),coord_right _ _ _ _ i (by simp; omega),
    coord_left _ _ _ _ i (by simp; omega),coord_left _ _ _ _ i (by simp; omega)] at bound
  simp only [List.map_take,List.map_drop,List.get_eq_getElem,List.getElem_map,adjacent] at *
  exact step bound

end EH26.Frame.Det48
