module

public import Green24.FlatGroup7
public import Green24.ThinGroup0
public import Green24.ApexGroup1
public import Green24.WideGroup1
public import Green24.BandGroup1
public import Green24.SingleGroup7

@[expose] public section

namespace Green24.Cone.Pair

theorem zone {p : Ray} {H : List Ray} {t : Fan} (ok : fanOK 7 H [] t = true)
    (cert : ∀ r ∈ simplices 7 t, Done r)
    (v : Valid p) (h : feasible H p) : Covered true p := by
  obtain ⟨r,hr,s⟩ := fan_sound rank_seven ok p h (by simp [vanish])
  exact cert r hr p v s

theorem restrict_zone {p : Ray} {H G : List Ray} (a : feasible H p) (b : feasible G p) :
    feasible (H++G) p := by
  intro w hw
  exact (List.mem_append.mp hw).elim (a w) (b w)

theorem zone_first {a x y : Cell} {u : Nat} {both : Bool}
    (d : Domain both a x y u) (crit : Admissible a x y u)
    (neg : ¬nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u a x y) :
    resolved both a x y u := by
  have hf := constraints d neg
  obtain ⟨_,_,_,reg,_,le,width,_⟩ := d
  suffices Covered both (rowRay a x y u) by
    obtain ⟨s,h⟩ := this
    exact strategy_sound (by omega) reg crit h
  cases both
  · exact fan_cover singleOK singleCertified _ hf
  change feasible doubleH _ at hf
  have v : Valid (rowRay a x y u) := ⟨a,x,y,u,rfl⟩
  let c := a.c+x.c+y.c
  let b := a.d+x.d+y.d
  by_cases low : 20*b < 3*c
  · by_cases wide : c ≤ 3*u
    · apply zone wideOK wideCertified v
      apply restrict_zone hf
      simp only [feasible,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,dot,rowRay]
      constructor <;> omega
    by_cases band : c ≤ 10*b
    · apply zone bandOK bandCertified v
      apply restrict_zone hf
      simp only [feasible,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,dot,rowRay]
      refine ⟨by omega,by omega,by omega⟩
    apply zone thinOK thinCertified v
    apply restrict_zone hf
    simp only [feasible,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,dot,rowRay]
    constructor <;> omega
  have room : u+b ≤ c := by
    rcases width with w|⟨e,_⟩
    · exact w
    have h := Nat.mul_le_mul (show c ≤ 20 by omega) (show b ≤ 3 from e)
    change 720 ≤ c*b at reg
    omega
  by_cases peak : c ≤ 2*a.c
  · apply zone apexOK apexCertified v
    apply restrict_zone hf
    simp only [feasible,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,dot,rowRay]
    refine ⟨by omega,by omega,by omega⟩
  apply zone flatOK flatCertified v
  apply restrict_zone hf
  simp only [feasible,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,dot,rowRay]
  refine ⟨by omega,by omega,by omega⟩

theorem resolve_zones (a x y : Cell) (u : Nat) (both : Bool)
    (d : Domain both a x y u) (crit : Admissible a x y u) :
    resolved both a x y u := by
  by_cases a1 : nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u a x y
  · by_cases a2 : nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u x y a
    · have t : ¬nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u y a x :=
        fun e => d.2.2.2.2.2.2.2.2 ⟨a1,a2,e⟩
      rw [rotate_domain,rotate_domain both x] at d
      rw [rotate_admissible,rotate_admissible x] at crit
      rw [rotate_resolved,rotate_resolved both x]
      apply zone_first d crit
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t
    rw [rotate_domain] at d
    rw [rotate_admissible] at crit
    rw [rotate_resolved]
    apply zone_first d crit
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a2
  exact zone_first d crit a1

end Green24.Cone.Pair
