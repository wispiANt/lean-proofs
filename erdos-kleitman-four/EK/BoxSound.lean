module

public import EK.Pack
public import EK.BoxCheck

@[expose] public section


namespace EK.Finite.Box
noncomputable section

theorem test_all (k : ℕ) (hk : 4 ≤ k) (hl : k ≤ 63) : test k 0 = true := by
  interval_cases k
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test27
  · exact test28
  · exact test29
  · exact test30
  · exact test31
  · exact test32
  · exact test33
  · exact test34
  · exact test35
  · exact test36
  · exact test37
  · exact test38
  · exact test39
  · exact test40
  · exact test41
  · exact test42
  · exact test43
  · exact test44
  · exact test45
  · exact test46
  · exact test47
  · exact test48
  · exact test49
  · exact test50
  · exact test51
  · exact test52
  · exact test53
  · exact test54
  · exact test55
  · exact test56
  · exact test57
  · exact test58
  · exact test59
  · exact test60
  · exact test61
  · exact test62
  · exact test63

abbrev ofQ (q : ℚ) : ℝ := q

/-- Negative of the final square majorant at an endpoint
of each of the three convexity reductions. -/
def margin (K : ℕ) (G : ℚ) (v : Row) (a b t m : ℝ) (y x : ℚ) : ℝ :=
  let k : Rat := K
  let N := n k
  let d := (k-1)/(3*k)
  let u := d*(k-2)/(3*k-1)
  let kap := k*(N-k)/(N*(N-1))
  let kap1 := (k+1)*(N-k-1)/(N*(N-1))
  let h3 := (moment N k).1
  let h4 := (moment N k).2.1
  let h22 := (moment N k).2.2
  let s3 := (moment N (k+1)).1
  let s4 := (moment N (k+1)).2.1
  let s22 := (moment N (k+1)).2.2
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let cubic := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3+
    2*(G-1/(N*G))*quartic
  let j := 1/(N*G)
  let D0 := v.J^2/(2*v.B)-d
  let H := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  let variance := 2*k/(9*k-3)
  let wcoef : ℚ := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wquad : ℚ := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  let z := G-13/5*x
  let const : ℚ := z*N*j^2+4*x*(3*k/N+j)^2
  let c := 1 + ((-E k : ℚ) : ℝ)*a
  let V := a*(1-a)
  let main := c*c + ((2*v.W : ℚ) : ℝ)*c + ofQ (v.W^2+2*gamma k*h*v.F^2-quartic/N) +
    ofQ (D0^2+H^2-2*D0*v.W)*a + ofQ (2*gamma k*(A2*v.tau^2+L))*t
  let wlin := (wcoef : ℝ) + ofQ (2*v.B)*c + ofQ (2*v.B*d)*a + ofQ (2*gamma k*A2*variance/kap)*b
  let cov := m-a*c
  let part := main + ofQ (-2*v.C)*m + ofQ (u-d)*cov + ofQ (u*d)*V
  let w := ((1/(1-y) : ℚ) : ℝ)*cov + ofQ (-y/(1-y))*V
  let val := part + ofQ ((1-u)*(1+d))*w + w*wlin + ↑wquad*(w*w)
  (-val) + ofQ (-cubic*const) + ofQ (-cubic*(z-2*j)/kap)*w

def corners (K : ℕ) (G : ℚ) (v : Row) (a b t : ℝ) : Prop :=
  let k : ℚ := K
  let d := (k-1)/(3*k)
  ∀ m ∈ [((-3*gamma k/5 : ℚ) : ℝ)*t,
    ((E k/6 : ℚ) : ℝ) + ofQ (1-2*E k/3)*a + ofQ (-2*E k/3)*t],
    ∀ y ∈ [d*(k-2)/(3*k-1),-d], ∀ x ∈ [0,(1/4 : ℚ)], 0 < margin K G v a b t m y x

private theorem select {X Y Z a b m : ℝ} {p q : Packed} {d : Deg} (u : Rep X Y Z p d a)
    (v : Rep X Y Z q d b) (h : m ∈ [a,b]) : ∃ r ∈ [p,q], Rep X Y Z r d m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨p, by simp, u⟩
  · exact ⟨q, by simp, v⟩

set_option maxHeartbeats 2000000 in
theorem square_sound {K : ℕ} {yl yh G : ℚ} {v : Row}
    (hs : square K yl yh G v = true) {X Y Z : ℝ}
    (hx : X ∈ Set.Icc (0:ℝ) 1) (hy : Y ∈ Set.Icc (0:ℝ) 1) (hz : Z ∈ Set.Icc (0:ℝ) 1) :
    let b := (v.lo : ℝ)*(1-X) + v.hi*X
    let t := b*((yl : ℝ)*(1-Y) + yh*Y)
    let a := (ofQ (A K) + ofQ (s₀ K)*b + ofQ (s₁ K - s₀ K)*t)*(1-Z) + (1/2+t)*Z
    corners K G v a b t := by
  intro b t a
  let k : Rat := K
  let N := n k
  let d := (k-1)/(3*k)
  let u := d*(k-2)/(3*k-1)
  let kap := k*(N-k)/(N*(N-1))
  let kap1 := (k+1)*(N-k-1)/(N*(N-1))
  let h3 := (moment N k).1
  let h4 := (moment N k).2.1
  let h22 := (moment N k).2.2
  let s3 := (moment N (k+1)).1
  let s4 := (moment N (k+1)).2.1
  let s22 := (moment N (k+1)).2.2
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let cubic := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3+
    2*(G-1/(N*G))*quartic
  let j := 1/(N*G)
  let D0 := v.J^2/(2*v.B)-d
  let H := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  let variance := 2*k/(9*k-3)
  let wcoef : ℚ := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wquad : ℚ := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  have ex := Rep.oX X Y Z
  have ey := Rep.oY X Y Z
  have ez := Rep.oZ X Y Z
  have ox := ex.add (Rep.X X Y Z)
  have oy := ey.add (Rep.Y X Y Z)
  have oz := ez.add (Rep.Z X Y Z)
  rw [sub_add_cancel] at ox oy oz
  have base := ox.mul oy
  have P := base.mul oz
  have b0 := (ex.sc v.lo).add ((Rep.X X Y Z).sc v.hi)
  have B := (b0.mul oy).mul oz
  have t0 := b0.mul ((ey.sc yl).add ((Rep.Y X Y Z).sc yh))
  have T := t0.mul oz
  have aa := ((((base.sc (A k)).add ((b0.mul oy).sc (s₀ K))).add (t0.sc (s₁ K-s₀ K))).mul ez).add
    (((base.sc (1/2)).add t0).mul (Rep.Z X Y Z))
  simp only [mul_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at P B T aa
  have c := P.add (aa.sc (-E k))
  have V := aa.mul (P.add (aa.sc (-1)))
  have P2 := P.mul P
  have P4 := P2.mul P2
  have main := ((((c.mul c).add ((c.mul P).sc (2*v.W))).add
      (P2.sc (v.W^2+2*gamma k*h*v.F^2-quartic/N))).add
      ((aa.mul P).sc (D0^2+H^2-2*D0*v.W))).add ((T.mul P).sc (2*gamma k*(A2*v.tau^2+L)))
  have wlin := ((((P.sc wcoef).add (c.sc (2*v.B))).add (aa.sc (2*v.B*d))).add
    (B.sc (2*gamma k*A2*variance/kap))).mul P
  intro m hm y hyy x hxx
  have lo := T.sc (-3*gamma k/5)
  have hi := ((P.sc (E k/6)).add (aa.sc (1-2*E k/3))).add (T.sc (-2*E k/3))
  simp only [mul_one] at hi
  obtain ⟨p, hp, pm⟩ := select lo hi hm
  have cov := (pm.mul P).add ((aa.mul c).sc (-1))
  have part := (((main.add ((pm.mul P).sc (-2*v.C))).add (cov.sc (u-d))).add (V.sc (u*d))).mul P2
  have w := (cov.sc (1/(1-y))).add (V.sc (-y/(1-y)))
  have val := ((part.add ((w.mul P2).sc ((1-u)*(1+d)))).add (w.mul wlin)).add ((w.mul w).sc wquad)
  let z := G-13/5*x
  let const : ℚ := z*N*j^2+4*x*(3*k/N+j)^2
  have final := ((val.sc (-1)).add (P4.sc (-cubic*const))).add ((w.mul P2).sc (-cubic*(z-2*j)/kap))
  have h1 := List.all_eq_true.mp hs p hp
  have h2 := List.all_eq_true.mp h1 y hyy
  have h3' := List.all_eq_true.mp h2 x hxx
  have res := final.pos h3' hx hy hz
  simp only [mul_one, show ((-1 : ℚ) : ℝ) = -1 by norm_num, neg_one_mul, ← sub_eq_add_neg] at res
  exact res

end
end EK.Finite.Box
