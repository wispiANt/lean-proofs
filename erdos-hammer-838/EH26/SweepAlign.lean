module

public import EH26.SweepKernel

/-! A finite proportionality test at one drop of the rational flag.
The scalar hypotheses are stated solely on pairs of coefficients. -/

@[expose] public section
namespace EH26.Sweep.Flags
variable {L I : Type}

/-- A common basis of a finite-dimensional rational vector space in the
reals would give such data. Ratios need not stay in the space. The cross
product test compares a*y with b*x in the containing field. -/
structure Directions (I : Type) where
  basis : Enum I
  sign : Coef I → Option Bool
  vanishes : ∀ x, sign x = none ↔ ∀ i, x i = 0
  same : Coef I → Coef I → Coef I → Coef I → Bool
  zero : ∀ a b, same a b (fun _ => 0) (fun _ => 0) = true
  additive : ∀ a b x y z w, same a b x y = true → same a b z w = true →
    same a b (plus x z) (plus y w) = true
  scale : ∀ a b x y r, same a b x y = true → same a b (times r x) (times r y) = true
  preserve : ∀ a b x y, sign a ≠ none → sign a = sign b → same a b x y = true →
    sign x = sign y
  /-- A rational strictly between two distinct real ratios, negated. -/
  separate : ∀ a b x y, sign a ≠ none → sign a = sign b → same a b x y ≠ true →
    ∃ r : Rat, let u := sign (plus x (times r a))
               let v := sign (plus y (times r b))
               u ≠ none ∧ v ≠ none ∧ u ≠ v

namespace Directions
variable (d : Directions I) (l r : L) (gs : List (Col L I))

def active := gs.any fun x => decide (d.sign (x l) ≠ none)

theorem active_iff : d.active l gs = true ↔ ∃ x ∈ gs, d.sign (x l) ≠ none := by
  simp [active]

theorem inactive (h : d.active l gs = false) {x} (hx : Span gs x) : d.sign (x l) = none := by
  apply (d.vanishes _).mpr
  intro i
  apply vanish _ _ _ hx
  intro y hy
  have hz : d.sign (y l) = none := by
    apply Classical.byContradiction
    intro nz
    have yes := (d.active_iff l gs).mpr ⟨y,hy,nz⟩
    simp [h] at yes
  exact (d.vanishes _).mp hz i

theorem kernel_exact (x : Col L I) :
    Span (kernel l d.basis.list gs) x ↔ Span gs x ∧ d.sign (x l) = none := by
  simp only [kernel_iff,d.vanishes,d.basis.all,true_implies]

def candidates (gs : List (Col L I)) :=
  gs ++ gs.flatMap fun x => gs.map (add x)

theorem mem_span {x : Col L I} (h : x ∈ candidates gs) : Span gs x := by
  rcases List.mem_append.mp h with g | a
  · exact .gen g
  obtain ⟨y,hy,s⟩ := List.mem_flatMap.mp a
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp s
  exact .sum (.gen hy) (.gen hz)

theorem anchor (hl : d.active l gs = true) (hr : d.active r gs = true) :
    ∃ x ∈ candidates gs, d.sign (x l) ≠ none ∧ d.sign (x r) ≠ none := by
  obtain ⟨x,hx,xl⟩ := (d.active_iff l gs).mp hl
  obtain ⟨y,hy,yr⟩ := (d.active_iff r gs).mp hr
  by_cases xr : d.sign (x r) = none
  · by_cases yl : d.sign (y l) = none
    · have left : add x y l = x l := by
        funext i
        change x l i + y l i = _
        rw [(d.vanishes _).mp yl i]
        grind
      have right : add x y r = y r := by
        funext i
        change x r i + y r i = _
        rw [(d.vanishes _).mp xr i]
        grind
      refine ⟨add x y,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)),?_,?_⟩
      · rwa [left]
      · rwa [right]
    · exact ⟨y,List.mem_append.mpr (.inl hy),yl,yr⟩
  · exact ⟨x,List.mem_append.mpr (.inl hx),xl,xr⟩

def align :=
  (candidates gs).any fun z =>
    decide (d.sign (z l) ≠ none) && decide (d.sign (z l) = d.sign (z r)) &&
    gs.all fun x => d.same (z l) (z r) (x l) (x r)

theorem align_sound (ok : d.align l r gs = true) (x : Col L I) (hx : Span gs x) :
    d.sign (x l) = d.sign (x r) := by
  simp only [align,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨z,_,⟨nz,eq⟩,all⟩ := ok
  exact d.preserve _ _ _ _ nz eq (generated gs hx
    (q := fun y => d.same (z l) (z r) (y l) (y r) = true) (d.zero _ _) all
    (fun _ _ => d.additive _ _ _ _ _ _) (fun _ _ => d.scale _ _ _ _ _))

theorem align_complete (hl : d.active l gs = true) (hr : d.active r gs = true)
    (agree : ∀ x, Span gs x → d.sign (x l) ≠ none → d.sign (x r) ≠ none →
      d.sign (x l) = d.sign (x r)) : d.align l r gs = true := by
  obtain ⟨z,hz,nz,nz'⟩ := d.anchor l r gs hl hr
  have span := mem_span gs hz
  have eq := agree z span nz nz'
  simp only [align,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨z,hz,⟨nz,eq⟩,fun x hx => ?_⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨q,lp,rp,ne⟩ := d.separate _ _ _ _ nz eq fail
  exact ne (agree (add x (mul q z)) (.sum (.gen hx) (.scale q span)) lp rp)

end Directions
end EH26.Sweep.Flags
