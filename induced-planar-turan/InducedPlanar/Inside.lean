module

public import InducedPlanar.Sun

@[expose] public section

open SimpleGraph List
namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V} {v x y z a b c : V}

private theorem Thin.flip (h : Thin G v x) : Thin G x v := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨p,q,fun t e f => h t f e⟩

private theorem thick (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬Thin G v x := by
  rintro ⟨p,q,h⟩
  have := h a va xa
  have := h b vb xb
  have := h c vc xc
  grind

/-- Only the three vertices of the central triangle can have three
or more common neighbors with the hub. -/
private theorem full (h : Sun G v)
    (vx : G.Adj v x) (vy : G.Adj v y) (vz : G.Adj v z) (va : G.Adj v a)
    (tx : ¬Thin G v x) (ty : ¬Thin G v y) (tz : ¬Thin G v z)
    (nd : [x,y,z,a].Nodup) : Thin G v a := by
  obtain ⟨p,q,r,i,j,k,_,cover,_,_,_,_,_,_,_,_,_,hi,hj,hk,_⟩ := h
  have central (u) (e : G.Adj v u) (t : ¬Thin G v u) : u = p ∨ u = q ∨ u = r := by
    have := (cover u).mp e
    grind
  by_contra ta
  have := central x vx tx
  have := central y vy ty
  have := central z vz tz
  have := central a va ta
  simp only [nodup_cons,mem_cons,not_or] at nd
  grind (splits := 20)

/-- Two ears of a six-vertex sun are independent. -/
private theorem separate (h : Sun G v) (vx : G.Adj v x) (vy : G.Adj v y)
    (tx : Thin G v x) (ty : Thin G v y) (xy : G.Adj x y) : False := by
  obtain ⟨p,q,r,i,j,k,nd,cover,pq,qr,rp,ip,iq,jq,jr,kr,kp,_,_,_,ij,jk,ki⟩ := h
  simp only [nodup_cons,mem_cons,not_or] at nd
  have vp := (cover p).mpr (by simp)
  have vq := (cover q).mpr (by simp)
  have vr := (cover r).mpr (by simp)
  have vi := (cover i).mpr (by simp)
  have vj := (cover j).mpr (by simp)
  have tp := thick vq vr vi pq rp.symm ip.symm qr.ne (by grind) (by grind)
  have tq := thick vp vr vi pq.symm qr iq.symm rp.ne.symm (by grind) (by grind)
  have tr := thick vp vq vj rp qr.symm jr.symm pq.ne (by grind) (by grind)
  have := (cover x).mp vx
  have := (cover y).mp vy
  have := xy.ne
  have := xy.symm
  grind (splits := 20)

/-- A sun at v forces a neighbor whose link is not a sun. -/
theorem sun_neighbor (h : Sun G v) : ∃ u, G.Adj v u ∧ ¬Sun G u := by
  obtain ⟨x,y,z,a,b,c,nd,cover,xy,yz,zx,ax,ay,_,_,cz,cx,ta,_⟩ := h
  simp only [nodup_cons,mem_cons,not_or] at nd
  have vx := (cover x).mpr (by simp)
  have vy := (cover y).mpr (by simp)
  have vz := (cover z).mpr (by simp)
  have va := (cover a).mpr (by simp)
  by_contra! all
  have tv := thick xy zx.symm ax.symm vy vz va yz.ne ay.ne.symm (by grind)
  have ty := thick vx.symm zx.symm ax.symm vy.symm yz ay.symm vz.ne va.ne (by grind)
  have tz := thick vx.symm xy cx.symm vz.symm yz.symm cz.symm vy.ne
    ((cover c).mpr (by simp)).ne (by grind)
  have thin := full (all x vx) vx.symm xy zx.symm ax.symm tv ty tz (by
    simp only [nodup_cons,mem_cons,mem_nil_iff,nodup_nil]
    grind)
  exact separate (all a va) va.symm ax ta.flip thin.flip vx

theorem fan_gap (middle : Prop) : Gap (fan middle) := by
  let B := runBound 5 + 1
  apply gap_of_core (C := (B+2) * (14+(2*B+1)*4+B*4)) (by positivity)
  intro V _ G _ hp h2 hd hf
  have hw := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hp
  apply fan_bound (fan_link hf) hp h2 hd
  · exact fun u hu => (highSun hw hf hu).1.le
  intro u hu
  obtain ⟨v,e,h⟩ := sun_neighbor (highSun hw hf hu).2
  exact ⟨v,e,fun hv => h (highSun hw hf hv).2⟩

variable {W : Type*} {F : SimpleGraph W} [Finite W]

theorem inside (h : InClass F) : Gap F :=
  gap_of_templates path_gap fan_gap h

theorem classification_proof (F : SimpleGraph W) :
    (InClass F ↔ Gap F) ∧ (¬ InClass F ↔ Often F) ∧
    (¬ InClass F ↔ ∀ n ≥ 6, Papers.arxiv_2604_25829.inducedPlanarExtremalNumber n F = 3*n-6) :=
  classification_of_inside inside

end PlanarTuran
