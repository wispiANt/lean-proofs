module

public import EH26.SweepColumn

/-! Finite enumeration of legal column generators on a bounded word. -/

@[expose] public section
namespace EH26.Sweep.Pivot
open Erdos838.Group Flags EH25.SweepCodes
variable {A : Nat} {D L I X : Type}

def arrays (xs : List X) (fallback : X) : Nat → List (Nat → X)
  | 0 => [fun _ => fallback]
  | n+1 => xs.flatMap fun x => (arrays xs fallback n).map fun f => put f n x

theorem arrays_cover (xs : List X) (fallback : X) (f : Nat → X) (n : Nat)
    (h : ∀ i, i < n → f i ∈ xs) :
    ∃ g ∈ arrays xs fallback n, ∀ i, i < n → g i = f i := by
  induction n with
  | zero => exact ⟨_,List.mem_singleton_self _,fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := ih (fun i hi => h i (by omega))
    refine ⟨_,List.mem_flatMap.mpr ⟨f n,h n (by omega),List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    intro i hi
    by_cases eq : i = n
    · simp [put,eq]
    · simp [put,eq,e i (by omega)]

structure Catalog (t : Base A D L I) where
  datum : Enum D
  labels : Enum L
  available : ∀ d b c ps, Decidable (t.allowed d b c ps)

def legal (t : Base A D L I) (cat : Catalog t) (w : Word A) (r : Nat)
    (d : D) (j : Nat → Nat) :=
  decide (t.arity d ≤ r) &&
  ((List.range (t.arity d)).all fun v =>
    decide (j v < w.n) && (List.range v).all fun u => decide (j u < j v)) &&
  @decide _ (cat.available d (w.color w.p) w.alt (pattern w j (t.arity d)))

variable (t : Base A D L I) (cat : Catalog t) (w : Word A) (r : Nat)

theorem legal_iff (d : D) (j : Nat → Nat) (a : Rat) :
    legal t cat w r d j = true ↔ Good (weighted t) r w (d,a) j := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨fun ⟨⟨h,q⟩,p⟩ => ⟨h,fun i hi => (q i hi).1,fun i j ij hj => (q j hj).2 i ij,p⟩,
    fun h => ⟨⟨h.small,fun v hv => ⟨h.fits v hv,fun u hu => h.strict u v hu hv⟩⟩,h.available⟩⟩

def generators : List (Column L I) :=
  cat.datum.list.flatMap fun d =>
    (((arrays (List.range w.n) 0 (t.arity d)).filter (legal t cat w r d)).map
      (fun j => column t w (.atom (d,1) j)))

theorem generator_realized (x : Column L I) (hx : x ∈ generators t cat w r) :
    ∃ e, Expr.Legal (weighted t) r w e ∧ column t w e = x := by
  obtain ⟨d,_,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨.atom (d,1) j,(legal_iff t cat w r d j _).mp (List.mem_filter.mp hj).2,rfl⟩

theorem column_ext (d : D × Rat) (j k : Nat → Nat) (e : ∀ i, i < t.arity d.1 → j i = k i) :
    column t w (.atom d j) = column t w (.atom d k) := by
  funext q
  simp only [column,coeff,Expr.read,weighted]
  generalize t.arity d.1 = n at *
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Expr.part,Expr.part,ih (fun i hi => e i (by omega)),e n (by omega)]

theorem generator_complete (d : D × Rat) (j : Nat → Nat) (h : Good (weighted t) r w d j) :
    Span (generators t cat w r) (column t w (.atom d j)) := by
  obtain ⟨k,hk,eq⟩ := arrays_cover (List.range w.n) 0 j (t.arity d.1)
    (fun i hi => List.mem_range.mpr (h.fits i hi))
  have good : Good (weighted t) r w (d.1,1) k := by
    refine ⟨h.small,fun i hi => ?_,fun u v hu hv => ?_,?_⟩
    · rw [eq i hi]
      exact h.fits i hi
    · rw [eq u (Nat.lt_trans hu hv),eq v hv]
      exact h.strict u v hu hv
    · have same : pattern w k (t.arity d.1) = pattern w j (t.arity d.1) := by
        apply List.map_congr_left
        intro i hi
        rw [eq i (List.mem_range.mp hi)]
      change t.allowed d.1 _ _ (pattern w k (t.arity d.1))
      rw [same]
      exact h.available
  have gen : column t w (.atom (d.1,1) k) ∈ generators t cat w r :=
    List.mem_flatMap.mpr ⟨d.1,cat.datum.all _,List.mem_map.mpr ⟨k,
      List.mem_filter.mpr ⟨hk,(legal_iff t cat w r _ _ 1).mpr good⟩,rfl⟩⟩
  have span := Span.scale d.2 (Span.gen gen)
  rw [← column_scale,scale,Rat.mul_one] at span
  rw [← column_ext t w d k j eq]
  exact span

theorem expression_span (e : Expr (D × Rat)) (h : e.Legal (weighted t) r w) :
    Span (generators t cat w r) (column t w e) := by
  induction e with
  | atom d j => exact generator_complete _ _ _ _ d j h
  | add x y ix iy => exact .sum (ix h.1) (iy h.2)
  | sub x y ix iy =>
    have eq : column t w (.sub x y) = add (column t w x) (mul (-1) (column t w y)) := by
      funext q i
      simp only [column,coeff,Expr.read,sub_apply,add,mul,plus,times]
      grind
    rw [eq]
    exact .sum (ix h.1) (.scale _ (iy h.2))

theorem span_expression (x : Column L I) (h : Span (generators t cat w r) x) :
    x = zero _ _ ∨ ∃ e, Expr.Legal (weighted t) r w e ∧ column t w e = x := by
  induction h with
  | nil => exact .inl rfl
  | gen h => exact .inr (generator_realized t cat w r _ h)
  | @sum x y _ _ ix iy =>
    rcases ix with rfl | ⟨e,he,rfl⟩
    · have eq : add (zero _ _) y = y := by funext l i; simp [add,zero,plus]; grind
      rwa [eq]
    rcases iy with rfl | ⟨f,hf,rfl⟩
    · have eq : add (column t w e) (zero _ _) = column t w e := by
        funext l i; simp [add,zero,plus]; grind
      exact .inr ⟨e,he,eq.symm⟩
    · exact .inr ⟨.add e f,⟨he,hf⟩,rfl⟩
  | @scale a x _ ih =>
    rcases ih with rfl | ⟨e,he,rfl⟩
    · exact .inl (by funext l i; simp [mul,times,zero])
    · exact .inr ⟨scale a e,legal_scale t w a e he,column_scale t w a e⟩

end EH26.Sweep.Pivot
