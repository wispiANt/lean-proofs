module

public import EH26.ProductCode

/-! Complete the upper comparison from the equal-multiplicity marker
hypothesis. The stride clears only the entry weights. No common
denominator for the letter laws or asymptotic multinomial estimate is
required. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt EH25.Opt.Log RealPlane Erdos838.Geometry

private theorem small (x y : Rat) (px : 0 ≤ x) (py : 0 < y) :
    ∃ e : Rat, 0 < e ∧ ∀ a ≤ e, a*x < y := by
  obtain ⟨m,_,p,h⟩ := huge y x py 0
  have pos := Rat.natCast_pos.mpr p
  refine ⟨(m:Rat)⁻¹,Rat.inv_pos.mpr pos,fun a ha => ?_⟩
  have u := Rat.mul_le_mul_of_nonneg_right ha px
  have v := Rat.mul_lt_mul_of_pos_left h (Rat.inv_pos.mpr pos)
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),Rat.one_mul] at v
  grind

private theorem margin {S N : Bit} {f g : Seq} (hs : S.Match f) (hn : N.Match g)
    {L U B : Rat} (pb : 1 ≤ B) (l : S.Lower L) (u : N.Upper U) :
    ∃ ε : Rat, 0 < ε ∧ (Eventually fun n => L+4*ε < f n) ∧
      (Eventually fun n => g n < U-(10*B+1)*ε) := by
  obtain ⟨p,q,hp,hl,t⟩ := l
  obtain ⟨r,s,hr,hu,v⟩ := u
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr hs.den)
  have b := Rat.mul_pos (Rat.natCast_pos.mpr hr) (Rat.natCast_pos.mpr hn.den)
  have h := Rat.mul_pos (show 0 < 10*B+1 by grind) b
  obtain ⟨x,px,a⟩ := small (4*((p:Rat)*S.d)) (q-L*p*S.d) (by grind) (by grind)
  obtain ⟨y,py,c⟩ := small ((10*B+1)*((r:Rat)*N.d)) (U*r*N.d-s)
    (Rat.le_of_lt h) (by grind)
  let ε := if x ≤ y then x else y
  have e : 0 < ε ∧ ε ≤ x ∧ ε ≤ y := by unfold ε; split <;> grind
  have j := a ε e.2.1
  have k := c ε e.2.2
  obtain ⟨A,_,i⟩ := hs.lower (z:=L+4*ε) ⟨p,q,hp,by grind,t⟩
  obtain ⟨D,_,d⟩ := hn.upper (z:=U-(10*B+1)*ε) ⟨r,s,hr,by grind,v⟩
  exact ⟨ε,e.1,⟨A,i⟩,D,d⟩

private theorem grows {s : Nat} (ps : 0 < s) (C e : Rat) (p : 0 < e) :
    Eventually fun d => C < (d:Rat)*s*e := by
  have g := Rat.mul_pos (Rat.natCast_pos.mpr ps) p
  obtain ⟨D,_,_,t⟩ := huge _ C g 0
  refine ⟨D,fun d hd => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hd) (Rat.le_of_lt g)
  grind

theorem traces {k : Nat} (hk : 8 ≤ k) {u : Family} (hu : u ∈ Family.all k)
    (m : Markers u) {p : EH25.Opt.Point} (hp : u.menu.Domain p)
    {L U : Rat} (pl : 0 < L)
    (l : (u.menu.exactS p).Lower L) (a : (u.menu.exactN p).Upper U) :
    Traces L U := by
  have reg := u.regular hu
  have eq := ((Family.all_iff _ _).mp hu).1
  have pk : 0 < u.k := by omega
  obtain ⟨hs,hn⟩ := Menu.exact_match reg hp
  obtain ⟨ε,pe,x,y⟩ := margin hs hn reg.pos l a
  obtain ⟨s,ps,j⟩ := stocks hp
  have t := grows ps 1 1 (by decide)
  have f := grows ps (2*L+4) ε pe
  have g := grows ps ((u.k:Rat)+1) ε pe
  have h := grows ps (2*u.k*varianceRate u.menu p) (ε*ε) (Rat.mul_pos pe pe)
  obtain ⟨D,step⟩ := (t.and f).and (g.and h)
  refine ⟨s,D,ps,fun d hd => ?_⟩
  obtain ⟨⟨pr,room⟩,big,var⟩ := step d hd
  let R := (d:Rat)*s
  have r : 1 ≤ R := by unfold R; grind
  have tr : 0 < R := by grind
  obtain ⟨is,st⟩ := j d
  obtain ⟨c,i,e,⟨strategy⟩⟩ := supply m st.support
  have order := st.permute e
  have pack := packing reg hp order pk tr pl pe (by grind) (Rat.le_of_lt var) x
  have late : Eventually fun n => 0 < n := ⟨1,fun _ h => h⟩
  obtain ⟨n,⟨ts,z⟩,ok,pn⟩ := (pack.and (y.and late)).some
  obtain ⟨v,len,code,valid,bd⟩ := realize hu hp order.mem strategy z
  let b := width u.menu p R ε n
  refine ⟨ts.length,v,price u i b,load u i b .cup,load u i b .cap,
    code,valid,bd _,bd _,?_,?_⟩
  · rw [z.len,Nat.log2_two_pow]
    exact Rat.le_of_lt (round (R*L) (Rat.le_of_lt (Rat.mul_pos tr pl))).1
  · rw [len,z.len,Nat.log2_two_pow]
    exact budget reg hp order r pe pl (Rat.le_of_lt big) (Rat.le_of_lt room) pn ok

theorem traceProducts : TraceProducts Markers := by
  intro k hk u hu hm p hp L U pl _ l a
  exact traces hk hu hm hp pl l a

theorem of_markers {marked : Family → Prop}
    (h : ∀ k, 8 ≤ k → ∀ u ∈ Family.all k, marked u → Markers u) :
    TraceProducts marked := by
  intro k hk u hu hm
  exact traceProducts k hk u hu (h k hk u hu hm)

theorem product : EH25.Opt.Product Markers tests := trace_product traceProducts

end EH26.Geo.Words
