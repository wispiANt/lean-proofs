module

public import Green24.Faces

@[expose] public section

namespace Green24.Cone

def singleH : List Ray :=
  [⟨1,0,0,0,0,0,0⟩,
   ⟨0,1,0,0,0,0,0⟩,
   ⟨0,0,1,0,0,0,0⟩,
   ⟨0,0,0,1,0,0,0⟩,
   ⟨0,0,0,0,1,0,0⟩,
   ⟨0,0,0,0,0,1,0⟩,
   ⟨0,0,0,0,0,0,1⟩,
   ⟨1,1,1,0,0,0,-1⟩,
   ⟨-1,-1,-1,100,100,100,0⟩,
   ⟨1,1,1,-1,-1,-1,0⟩,
   ⟨203,203,-397,300,300,300,-400⟩,
   ⟨203,-397,-397,300,300,300,200⟩,
   ⟨2,2,2,2,2,2,2⟩,
   ⟨8,2,-4,2,2,-4,2⟩,
   ⟨2,-4,8,2,-4,2,2⟩,
   ⟨8,-4,2,2,-4,-4,2⟩,
   ⟨-4,8,2,-4,2,2,2⟩,
   ⟨2,8,-4,-4,2,-4,2⟩,
   ⟨-4,2,8,-4,-4,2,2⟩,
   ⟨2,2,2,-4,-4,-4,2⟩]

def doubleH : List Ray :=
  [⟨1,0,0,0,0,0,0⟩,
   ⟨0,1,0,0,0,0,0⟩,
   ⟨0,0,1,0,0,0,0⟩,
   ⟨0,0,0,1,0,0,0⟩,
   ⟨0,0,0,0,1,0,0⟩,
   ⟨0,0,0,0,0,1,0⟩,
   ⟨0,0,0,0,0,0,1⟩,
   ⟨1,1,1,0,0,0,-1⟩,
   ⟨-1,-1,-1,100,100,100,0⟩,
   ⟨1,1,1,-1,-1,-1,0⟩,
   ⟨103,328,-122,150,150,150,-400⟩,
   ⟨103,-272,-122,150,150,150,200⟩,
   ⟨2,2,2,2,2,2,2⟩,
   ⟨8,2,-4,2,2,-4,2⟩,
   ⟨2,-4,8,2,-4,2,2⟩,
   ⟨8,-4,2,2,-4,-4,2⟩,
   ⟨-4,8,2,-4,2,2,2⟩,
   ⟨2,8,-4,-4,2,-4,2⟩,
   ⟨-4,2,8,-4,-4,2,2⟩,
   ⟨2,2,2,-4,-4,-4,2⟩]

def halfspaces (both : Bool) := if both then doubleH else singleH

def FirstCover : Prop := ∀ (both : Bool) (p : Ray), feasible (halfspaces both) p → Covered both p

theorem constraints {a x y : Cell} {u : Nat} {both : Bool} (d : Domain both a x y u)
    (neg : ¬nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u a x y) :
    feasible (halfspaces both) (rowRay a x y u) := by
  obtain ⟨_,ratio,small,_,_,le,_,sl,_⟩ := d
  unfold Cell.mass at sl
  unfold nonnegative tariff at neg
  cases both <;>
    simp only [feasible,halfspaces,if_true,if_false,Bool.false_eq_true,singleH,doubleH,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,dot,rowRay] at * <;>
    repeat' apply And.intro
  all_goals omega

def Admissible (a x y : Cell) (u : Nat) :=
  let m := a.c+x.c+y.c+(a.d+x.d+y.d)
  3*(G4 x.c a.mass u+G4 y.c x.mass u+G4 a.c y.mass u)+9+4*((m-u)*(m-u)) ≥ 4*(m*m)

theorem first_sound (proof : FirstCover) {a x y : Cell} {u : Nat} {both : Bool}
    (d : Domain both a x y u) (crit : Admissible a x y u)
    (neg : ¬nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u a x y) :
    resolved both a x y u := by
  obtain ⟨s,h⟩ := proof both _ (constraints d neg)
  obtain ⟨_,_,_,reg,_,le,_⟩ := d
  exact strategy_sound (by omega) reg crit h

theorem rotate_domain (both : Bool) (a x y : Cell) (u : Nat) :
    Domain both a x y u ↔ Domain both x y a u := by
  simp only [Domain,margins,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  grind

theorem rotate_admissible (a x y : Cell) (u : Nat) :
    Admissible a x y u ↔ Admissible x y a u := by
  simp only [Admissible,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rotate_resolved (both : Bool) (a x y : Cell) (u : Nat) :
    resolved both a x y u ↔ resolved both x y a u := by
  simp only [resolved,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Int.add_assoc,Int.add_comm,Int.add_left_comm]

theorem resolve_first (proof : FirstCover) (a x y : Cell) (u : Nat) (both : Bool)
    (d : Domain both a x y u) (crit : Admissible a x y u) :
    resolved both a x y u := by
  by_cases a1 : nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u a x y
  · by_cases a2 : nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u x y a
    · have t : ¬nonnegative both (a.c+x.c+y.c) (a.d+x.d+y.d) u y a x :=
        fun e => d.2.2.2.2.2.2.2.2 ⟨a1,a2,e⟩
      rw [rotate_domain,rotate_domain both x] at d
      rw [rotate_admissible,rotate_admissible x] at crit
      rw [rotate_resolved,rotate_resolved both x]
      apply first_sound proof d crit
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t
    rw [rotate_domain] at d
    rw [rotate_admissible] at crit
    rw [rotate_resolved]
    apply first_sound proof d crit
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a2
  exact first_sound proof d crit a1

end Green24.Cone
