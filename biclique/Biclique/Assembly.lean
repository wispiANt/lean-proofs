module
public import Biclique.Finish
public import Biclique.Color
public import Biclique.Graph
public import Biclique.Seed
public section
namespace Biclique

theorem assemble {R s n d M : ℕ} (base : ExistsLoom R s n d)
    (hd : 0 < d) (hn : 10*d ≤ n) (hs : 1 ≤ s) (hl : s ≤ R)
    (hm : 100*(100*s*R)^2 ≤ M) : Obstruction (100*s*R*s*M) := by
  obtain ⟨B,ib,nb,X,Y,h⟩ := base
  have pos : 1 ≤ 100*s := by omega
  have hr : 100*s^2 ≤ 100*s*R := by nlinarith
  have hm' : 0 < M := by
    have : 1 ≤ 100*s*R := Nat.mul_pos pos (hs.trans hl)
    nlinarith
  let : NeZero (100*s) := ⟨by omega⟩
  have lp := product h (serial (D := 100*s)) (hs.trans hl) hs pos le_rfl (by omega)
  rw [mul_comm R, mul_one,mul_one,mul_one] at lp
  exact colorLift lp hm' (hard lp hd hn spreadSerial hs hr hm)

theorem wordConstruction (M : ℕ) (h : 100*rank^2 ≤ M) :
    Obstruction (rank*small*M) :=
  assemble (powers seed 99) (by decide) (by decide) (by decide) (by decide) h

theorem largeEnough : 2 ≤ rank*small*(100*rank^2) := by decide
end Biclique
