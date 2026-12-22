module

public import EH26.GeoShearMin

/-!
Change of Cauchy representatives. Each label may independently be
replaced by any equivalent name for the same point.
-/

@[expose] public section
namespace EH26.Geo.RealPlane

def Equivalent (a b : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → Eventually fun n => -ε < a n-b n ∧ a n-b n < ε

variable {a b c d : Nat → Rat}

theorem Equivalent.symm (u : Equivalent a b) : Equivalent b a :=
  fun e h => (u e h).mono fun _ t => by grind

theorem Equivalent.trans (u : Equivalent a b) (v : Equivalent b c) : Equivalent a c := by
  intro e h
  have eq := Rat.div_mul_cancel (a:=e) (show (2:Rat) ≠ 0 by decide)
  have p : 0 < e/2 := by grind
  exact ((u _ p).and (v _ p)).mono fun _ t => by grind

theorem Equivalent.sub (u : Equivalent a b) (v : Equivalent c d) :
    Equivalent (fun i => a i-c i) (fun i => b i-d i) := by
  intro e h
  have eq := Rat.div_mul_cancel (a:=e) (show (2:Rat) ≠ 0 by decide)
  have p : 0 < e/2 := by grind
  exact ((u _ p).and (v _ p)).mono fun _ t => by grind

theorem Equivalent.scale (u : Equivalent a b) (v : Cauchy c) :
    Equivalent (fun i => c i*a i) (fun i => c i*b i) := by
  obtain ⟨M,m,t⟩ := v.bound
  intro e he
  have p : 0 < e/M := (Rat.lt_div_iff m).mpr (by grind)
  have eq := Rat.div_mul_cancel (a:=e) (Rat.ne_of_gt m)
  apply (t.and (u _ p)).mono
  rintro i ⟨⟨lo,hi⟩,l,h⟩
  have x := small_product m lo hi l h
  have y := small_product m (show -M < -c i by grind) (show -c i < M by grind) l h
  grind

theorem Equivalent.mul (u : Equivalent a b) (v : Equivalent c d) (ca : Cauchy a) (cd : Cauchy d) :
    Equivalent (fun i => a i*c i) (fun i => b i*d i) := by
  apply (v.scale ca).trans
  simpa only [Rat.mul_comm] using u.scale cd

theorem Equivalent.forward (u : Equivalent a b) (h : Pos a) : Pos b := by
  obtain ⟨e,p,h⟩ := h
  have eq := Rat.div_mul_cancel (a:=e) (show (2:Rat) ≠ 0 by decide)
  have k : 0 < e/2 := by grind
  exact ⟨_,k,(h.and (u _ k)).mono fun _ t => by grind⟩

theorem Equivalent.pos (u : Equivalent a b) : Pos a ↔ Pos b := ⟨u.forward,u.symm.forward⟩

end EH26.Geo.RealPlane
