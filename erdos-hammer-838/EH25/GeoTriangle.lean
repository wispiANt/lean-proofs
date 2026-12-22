module

public import EH25.GeoHull

/-!
A fixed-anchor triangle cover of the rational hull of a finite set.
The proof uses one-dimensional separation on the pencil of linear
forms through the point to be covered.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane
open EH25.Geo.Separation

def Triangle (a b c : Point) : Region := Hull (fun p => p = a ∨ p = b ∨ p = c)

private theorem common (x y u v : Rat) (a : 0 ≤ u) (b : 0 ≤ v)
    (p : u = 0 → 0 < x) (q : v = 0 → 0 < y) :
    ∃ t : Rat, 0 < x+t*u ∧ 0 < y+t*v := by
  have one (r s : Rat) (_ : 0 ≤ s) (h : s = 0 → 0 < r) : ∃ t : Rat, 0 < r+t*s := by
    by_cases e : s = 0
    · have := h e
      exact ⟨0,by grind⟩
    · have w := Rat.div_mul_cancel (a:=1-r) e
      exact ⟨(1-r)/s,by grind⟩
  obtain ⟨c,h⟩ := one x u a p
  obtain ⟨d,k⟩ := one y v b q
  rcases (Rat.le_total : c ≤ d ∨ d ≤ c) with r|r
  · have := Rat.mul_le_mul_of_nonneg_right r a
    exact ⟨d,by grind⟩
  · have := Rat.mul_le_mul_of_nonneg_right r b
    exact ⟨c,by grind⟩

private theorem opposite_sign (U V : Point → Rat) (au : Affine U) (av : Affine V)
    (a b : Point) (na : U a < 0) (pb : 0 < U b)
    (good : ∀ x, Hull (fun y => y = a ∨ y = b) x → U x = 0 → 0 < V x) :
    ∃ t : Rat, 0 < V a + t*U a ∧ 0 < V b + t*U b := by
  let ratio := U b / (U b-U a)
  have den : 0 < U b-U a := by grind
  have nz := Rat.ne_of_gt den
  have lo : 0 < ratio := (Rat.lt_div_iff den).mpr (by grind)
  have hi : ratio < 1 := (Rat.div_lt_iff den).mpr (by grind)
  let w := mix ratio b a
  have z : U w = 0 := by
    have e : ratio*(U b-U a) = U b := Rat.div_mul_cancel nz
    unfold w
    rw [au]
    grind
  have pos := good w (.join (.vertex (.inr rfl)) (.vertex (.inl rfl)) lo hi) z
  let t := (V a-V b)/(U b-U a)
  have e : t*(U b-U a) = V a-V b := Rat.div_mul_cancel nz
  have eq : V a+t*U a = V b+t*U b := by grind
  have lift : V w+t*U w = V a+t*U a := by
    unfold w
    rw [au,av]
    have q := congrArg (fun x : Rat => ratio*x) eq
    grind
  rw [z,Rat.mul_zero,Rat.add_zero] at lift
  exact ⟨t,by grind⟩

private theorem pair_direction (U V : Point → Rat) (au : Affine U) (av : Affine V)
    (a b : Point) (good : ∀ x, Hull (fun y => y = a ∨ y = b) x → U x = 0 → 0 < V x) :
    ∃ t : Rat, 0 < V a + t*U a ∧ 0 < V b + t*U b := by
  have l := good a (.vertex (.inl rfl))
  have r := good b (.vertex (.inr rfl))
  by_cases p : U a < 0 ∧ 0 < U b
  · exact opposite_sign U V au av a b p.1 p.2 good
  by_cases q : U b < 0 ∧ 0 < U a
  · obtain ⟨t,h,k⟩ := opposite_sign U V au av b a q.1 q.2 (fun x hx => good x
      (flatten_hull (fun y hy => .vertex (Or.symm hy)) hx))
    exact ⟨t,k,h⟩
  by_cases both : 0 ≤ U a ∧ 0 ≤ U b
  · exact common _ _ _ _ both.1 both.2 l r
  obtain ⟨t,h,k⟩ := common (V a) (V b) (-U a) (-U b) (by grind) (by grind)
    (fun e => l (by grind)) (fun e => r (by grind))
  exact ⟨-t,by grind⟩

theorem pencil (xs : List Point) (p : Point) (hp : Hull (fun x => x ∈ xs) p)
    (U V : Point → Rat) (au : Affine U) (av : Affine V) (up : U p = 0) (vp : V p = 0) :
    ∃ a ∈ xs, ∃ b ∈ xs, ∃ w, Hull (fun y => y = a ∨ y = b) w ∧ U w = 0 ∧ V w ≤ 0 := by
  apply Classical.byContradiction
  intro no
  let P := fun a t => 0 < V a+t*U a
  have iv (a : Point) : Interval (P a) := by
    intro x y z xy yz h k
    unfold P at *
    rcases (Rat.le_total : 0 ≤ U a ∨ U a ≤ 0) with r|r
    · have := Rat.mul_le_mul_of_nonneg_right xy r;grind
    · have := Rat.mul_le_mul_of_nonneg_right yz (show 0 ≤ -U a by grind);grind
  have pair : ∀ a ∈ xs, ∀ b ∈ xs, ∃ t, P a t ∧ P b t := by
    intro a ha b hb
    apply pair_direction U V au av a b
    intro w hw e
    exact Rat.not_le.mp (fun n => no ⟨a,ha,b,hb,w,hw,e,n⟩)
  obtain ⟨t,h⟩ := helly xs P iv pair
  have lin : Affine (fun a => V a+t*U a) := by
    intro s a b
    dsimp only
    rw [au,av];grind
  have pos := positive lin h p hp
  rw [up,vp] at pos
  grind

private theorem cancel' {x y : Rat} (p : 0 < x) (e : x*y = 0) : y = 0 := by
  have k : x⁻¹*(x*y) = 0 := by rw [e,Rat.mul_zero]
  rwa [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul] at k

/-- The two additional generators may coincide with each other or
the anchor. This includes point and segment hulls. -/
theorem triangle (xs : List Point) (a : Point) (ha : a ∈ xs)
    (p : Point) (hp : Hull (fun x => x ∈ xs) p) :
    ∃ b ∈ xs, ∃ c ∈ xs, Triangle a b c p := by
  by_cases e : a = p
  · exact ⟨a,ha,a,ha,.vertex (.inl e.symm)⟩
  let x := a.x-p.x
  let y := a.y-p.y
  let U := fun v : Point => x*(v.y-p.y)-y*(v.x-p.x)
  let V := fun v : Point => x*(v.x-p.x)+y*(v.y-p.y)
  have au : Affine U := by intro _ _ _;unfold U mix;grind
  have av : Affine V := by intro _ _ _;unfold V mix;grind
  have d : 0 < x*x+y*y := by
    have n : x ≠ 0 ∨ y ≠ 0 := by
      unfold x y
      cases a;cases p; simp only [ne_eq,Point.mk.injEq] at *;grind
    have sq (u : Rat) (nz : u ≠ 0) : 0 < u*u := by
      by_cases h : 0 < u
      · exact Rat.mul_pos h h
      · have z : 0 < -u := by grind
        have := Rat.mul_pos z z
        grind
    have := sq_nn x
    have := sq_nn y
    rcases n with l|l
    · have := sq x l;grind
    · have := sq y l;grind
  have uniq (v : Point) (h : U v = 0) (k : V v = 0) : v = p := by
    have r : v.x-p.x = 0 := by
      apply cancel' d
      unfold U at h
      unfold V at k
      grind
    have s : v.y-p.y = 0 := by
      apply cancel' d
      unfold U at h
      unfold V at k
      grind
    cases v;cases p;simp only [Point.mk.injEq] at *;grind
  obtain ⟨b,hb,c,hc,w,hw,zero,le⟩ :=
    pencil xs p hp U V au av (by unfold U;grind) (by unfold V;grind)
  have low : Triangle a b c w := flatten_hull (V:=fun v => v=a ∨ v=b ∨ v=c)
    (fun v h => .vertex (.inr h)) hw
  refine ⟨b,hb,c,hc,?_⟩
  by_cases z : V w = 0
  · rw [uniq w zero z] at low
    exact low
  have va : 0 < V a := d
  have ua : U a = 0 := by unfold U x y;grind
  have den : 0 < V a-V w := by grind
  let t := V a/(V a-V w)
  have l : 0 < t := (Rat.lt_div_iff den).mpr (by grind)
  have h : t < 1 := (Rat.div_lt_iff den).mpr (by grind)
  have u : U (mix t a w) = 0 := by rw [au,ua,zero];grind
  have v : V (mix t a w) = 0 := by
    have eq : t*(V a-V w) = V a := Rat.div_mul_cancel (Rat.ne_of_gt den)
    rw [av];clear_value t;grind
  rw [← uniq _ u v]
  exact .join (.vertex (.inl rfl)) low l h

end EH25.Geo.Cutting
