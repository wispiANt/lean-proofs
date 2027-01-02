module

public import Green24.Strategy

@[expose] public section

namespace Green24.Cone

def resolved (both : Bool) (a x y : Cell) (u : Nat) :=
  let c := a.c+x.c+y.c
  let d := a.d+x.d+y.d
  let R := rawCharge (c+d) c d (a.c*a.d+x.c*x.d+y.c*y.d)
      (x.c*a.d+y.c*x.d+a.c*y.d) (y.c*a.d+a.c*x.d+x.c*y.d) u both
  300*((G4 x.c a.mass u:Int)+G4 y.c x.mass u+G4 a.c y.mass u)+900 ≤ R ∨
    ∃ n : Int, 0 ≤ n ∧ n < 16 ∧
      1200*(slotPrice x.c a.c a.d u n + slotPrice y.c x.c x.d u n +
        slotPrice a.c y.c y.d u n)+(16-n)*16*(32-n)*floorCost c u ≤
          (16-n)*16*32*(R-1800)

private theorem excluded_false {c d m u g : Nat} (le : u ≤ m)
    (reg : 720 ≤ c*d)
    (crit : 3*g+9+4*((m-u)*(m-u)) ≥ 4*(m*m))
    (ex : 225*(g:Int)+((c:Int)*d+(c:Int)*d-300*((m:Int)*u+(m:Int)*u-(u:Int)*u)) ≤ 0) :
    False := by
  have r : (720:Int) ≤ (c:Int)*d := by omega
  have k := Int.ofNat_le.mpr crit
  simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub le] at k
  grind

theorem strategy_sound {a x y : Cell} {u : Nat} {both : Bool} {s : Strategy}
    (le : u ≤ a.c+x.c+y.c+(a.d+x.d+y.d))
    (reg : 720 ≤ (a.c+x.c+y.c)*(a.d+x.d+y.d))
    (crit : let m := a.c+x.c+y.c+(a.d+x.d+y.d)
            3*(G4 x.c a.mass u+G4 y.c x.mass u+G4 a.c y.mass u)+9+4*((m-u)*(m-u)) ≥ 4*(m*m))
    (h : value both s (rowRay a x y u) (rowRay a x y u) ≤ 0) :
    resolved both a x y u := by
  have cg := sumG_diag a x y u
  have ce := cost_diag both a x y u
  have be := base_diag a x y u
  dsimp only at cg ce be crit
  cases s with
  | excluded =>
    simp only [value,cg,base,sym] at h
    exfalso
    apply excluded_false le reg crit
    simpa only [rowRay,Ray.m,Ray.c,Ray.d,Int.natCast_add] using h
  | joint =>
    simp only [value,cg,ce] at h
    left
    omega
  | weighted r i j k =>
    let n : Int := r.val
    have lo : 0 ≤ n := by unfold n; omega
    have hi : n < 16 := by unfold n; omega
    right
    refine ⟨n,lo,hi,?_⟩
    have diag := sumW_diag a x y u n i j k
    dsimp only at diag
    simp only [value,ce] at h
    rw [← be]
    unfold n at *
    grind

def Covered (both : Bool) (p : Ray) :=
  ∃ s : Strategy, value both s p p ≤ 0

def Domain (both : Bool) (a x y : Cell) (u : Nat) :=
  let c := a.c+x.c+y.c
  let d := a.d+x.d+y.d
  0 < d ∧ 3*d ≤ 2*c ∧ c < 100*d ∧ 720 ≤ c*d ∧ 0 < u ∧ 2*u+d ≤ 2*c ∧
  (u+d ≤ c ∨ (d ≤ 3 ∧ u+d ≤ c+1)) ∧
  3*(min x.c a.mass+min y.c x.mass+min a.c y.mass)+u ≥ 2*(c+d) ∧
  ¬ margins both c d u a x y

def Cover : Prop := ∀ (both : Bool) (a x y : Cell) (u : Nat),
  Domain both a x y u → Covered both (rowRay a x y u)

theorem cover_sound (proof : Cover) (a x y : Cell) (u : Nat) (both : Bool)
    (d : Domain both a x y u)
    (crit : let m := a.c+x.c+y.c+(a.d+x.d+y.d)
            3*(G4 x.c a.mass u+G4 y.c x.mass u+G4 a.c y.mass u)+9+4*((m-u)*(m-u)) ≥ 4*(m*m)) :
    resolved both a x y u := by
  obtain ⟨s,h⟩ := proof both a x y u d
  obtain ⟨_,_,_,reg,_,le,_⟩ := d
  exact strategy_sound (by omega) reg crit h

end Green24.Cone
