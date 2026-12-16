module

public import EK.UniformCorners
public import EK.UniformCheck
public import EK.Poly4Sound
public import EK.ParamsEq

@[expose] public section


namespace EK.Large
open EK.Finite EK.Finite.Box

/-- Each polynomial in the table covers the whole half-line k ≥ 64.
The fourth polynomial variable is k − 64. -/
theorem uniform_corners (k : ℕ) (hk : 64 ≤ k)
    (v : Row) (hv : v ∈ EK.Large.rows) (a b t : ℝ)
    (hl : (v.lo : ℝ) ≤ b) (hu : b ≤ v.hi) (ht : 0 ≤ t) (ht' : t ≤ b)
    (ha : (A k : ℝ)+276/100*(b-t)+345/100*t ≤ a) (ha' : a ≤ 1/2+t) :
    corners k (515/1000) v a b t := by
  obtain ⟨X,hx,Y,hy,Z,hz,ex,ey,ez⟩ := parameterize hl hu ht ht' ha ha'
  have checkV := List.all_eq_true.mp verified_all v hv
  apply as_corners
  intro x hxx m w
  have chk := List.all_eq_true.mp checkV x hxx
  have chk' := List.all_eq_true.mp chk m (by cases m <;> simp)
  have hmw := List.all_eq_true.mp chk' w (by cases w <;> simp)
  have heq := Symbolic.params_eq k x (by exact_mod_cast hk) v
  have hA : (Symbolic.params x v).a0.val k = A k := congrArg Params.a0 heq
  have h := poly_pos hk v (Symbolic.params x v) m w hmw hx hy hz
  dsimp only at h
  rwa [heq, ex, ey, hA, ez] at h

end EK.Large
