module

public import EK.Poly4Real
public import EK.Scalar

@[expose] public section


namespace EK.Large
open EK.Finite
noncomputable section

private theorem Holds.choose {x y z r f g : ℝ} {p q : Frac} {d : Degree}
    (h : Holds x y z r p d f) (k : Holds x y z r q d g) (m : Bool) :
    Holds x y z r (if m then p else q) d (if m then f else g) := by
  cases m
  · exact k
  · exact h

set_option maxHeartbeats 2000000 in
theorem poly_pos {k : ℕ} (hk : 64 ≤ k) (v : Row) (p : Params Scalar) (m w : Bool)
    (hp : (poly v p m w).passes = true) {X Y Z : ℝ}
    (hx : X ∈ Set.Icc 0 1) (hy : Y ∈ Set.Icc 0 1) (hz : Z ∈ Set.Icc 0 1) :
    let b := (v.lo:ℝ)*(1-X)+v.hi*X
    let t := b*Y
    let a := (((p.a0.val k:ℚ):ℝ)+b*(276/100)+t*(69/100))*(1-Z)+(1/2+t)*Z
    0 < eval v (p.map (Scalar.val k)) m w a b t := by
  intro b t a
  let r := (k:ℝ)-64
  have ex := Holds.oX X Y Z r
  have ey := Holds.oY X Y Z r
  have ez := Holds.oZ X Y Z r
  have ox := ex.add (Holds.X X Y Z r)
  have oy := ey.add (Holds.Y X Y Z r)
  have oz := ez.add (Holds.Z X Y Z r)
  rw [sub_add_cancel] at ox oy oz
  have base := ox.mul oy
  have P := base.mul oz
  have b0 := (ex.scale v.lo).add ((Holds.X X Y Z r).scale v.hi)
  have B := (b0.mul oy).mul oz
  have t0 := b0.mul (Holds.Y X Y Z r)
  have T := t0.mul oz
  have aa := ((((base.scalar hk p.a0).add ((b0.mul oy).scale (276/100))).add
    (t0.scale (69/100))).mul ez).add (((base.scale (1/2)).add t0).mul (Holds.Z X Y Z r))
  simp only [mul_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at P B T aa
  rw [mul_comm (276/100 : ℝ), mul_comm (69/100 : ℝ)] at aa
  have c := P.add (aa.scalar hk p.ec)
  have V := aa.mul (P.add (aa.scale (-1)))
  have P2 := P.mul P
  have P4 := P2.mul P2
  have main := ((((c.mul c).add ((c.mul P).scale (2*v.W))).add
    (P2.scalar hk p.main0)).add ((aa.mul P).scalar hk p.mainA)).add
    ((T.mul P).scalar hk p.mainT)
  have wlin := ((((P.scalar hk p.wl0).add (c.scale (2*v.B))).add
    (aa.scalar hk p.wlA)).add (B.scalar hk p.wlB)).mul P
  have M := (((P.scalar hk p.mh0).add (aa.scalar hk p.mhA)).add
    (T.scalar hk p.mhT)).choose (T.scalar hk p.ml) m
  have cov := (M.mul P).add ((aa.mul c).scale (-1))
  have part := (((main.add ((M.mul P).scale (-2*v.C))).add
    (cov.scalar hk p.pc)).add (V.scalar hk p.pv)).mul P2
  have W := ((cov.scalar hk p.wd).add (V.scalar hk p.we)).choose
    ((cov.scalar hk p.wu).add (V.scalar hk p.wv)) w
  have val := ((part.add ((W.mul P2).scalar hk p.extra)).add (W.mul wlin)).add
    ((W.mul W).scalar hk p.wq)
  have last := ((val.scale (-1)).add (P4.scalar hk p.last0)).add
    ((W.mul P2).scalar hk p.lastW)
  have h := last.pos hp hx hy hz (sub_nonneg.mpr (by exact_mod_cast hk))
  simpa only [eval,Params.map, mul_one, Rat.cast_neg, Rat.cast_one, neg_one_mul,
    sub_eq_add_neg, a, b, t] using h
end
end EK.Large
