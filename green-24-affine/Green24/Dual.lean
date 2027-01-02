module

public import Green24.FiniteRun

@[expose] public section

namespace Green24.Run

/-- Two adjacent supporting lines of the kernel give the optimal
bound for an integer-valued argument at an intermediate price. -/
private theorem interpolate {s t r b B M K : Nat}
    (st : s*t ≤ r) (first : K ≤ M+t*b)
    (second : 0 < B → K+B ≤ M+t*b+b ∧ r ≤ s*t+s) :
    s*K + (r-s*t)*B ≤ s*M+r*b := by
  by_cases h : B ≤ b
  · have a := Nat.mul_le_mul_left s first
    have c := Nat.mul_le_mul_left (r-s*t) h
    rw [Nat.mul_add,← Nat.mul_assoc] at a
    have e : s*t*b+(r-s*t)*b=r*b := by rw [← Nat.add_mul,Nat.add_sub_of_le st]
    omega
  obtain ⟨p,q⟩ := second (by omega)
  have a := Nat.mul_le_mul_left s p
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add s M,← Nat.mul_assoc] at a
  have z := Nat.mul_le_mul_left (s-(r-s*t)) (show b ≤ B by omega)
  have e (x : Nat) : s*t*x+(r-s*t)*x=r*x := by rw [← Nat.add_mul,Nat.add_sub_of_le st]
  have g (x : Nat) : (r-s*t)*x+(s-(r-s*t))*x=s*x := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (show r-s*t ≤ s by omega)]
  have := e b
  have := g b
  have := g B
  omega

theorem support_le (x a u s r b : Nat) (pos : 0 < s) :
    s*kernel x (a+b) u ≤ support x a u s r+r*b := by
  let t := smaller (depth x u a) (r/s)
  let B := if t < smaller x u then x+u-(2*t+1+a) else 0
  let M := t*a+(x-t)*(u-t)
  have le : t ≤ min x u ∧ t ≤ (x+u-a)/2 ∧ t ≤ r/s := by
    simp only [t,depth,smaller_eq]; omega
  have st : s*t ≤ r := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp le.2.2
  have f : kernel x (a+b) u ≤ M+t*b := by
    have h := kernel_price (x:=x) (u:=u) (t:=t) (a+b) (by omega) (by omega)
    unfold M; rw [Nat.mul_add] at h; omega
  have g : 0 < B → kernel x (a+b) u+B ≤ M+t*b+b ∧ r ≤ s*t+s := by
    intro h
    unfold B at h ⊢
    split at h
    · rename_i e
      rw [if_pos e,smaller_eq] at *
      have price := kernel_price (x:=x) (u:=u) (t:=t+1) (a+b) (by omega) (by omega)
      have eq : (t+1)*(a+b)+(x-(t+1))*(u-(t+1))+(x+u) = M+t*b+b+(2*t+1+a) := by
        have : x=t+1+(x-(t+1)) := by omega
        have : u=t+1+(u-(t+1)) := by omega
        have : x-t=x-(t+1)+1 := by omega
        have : u-t=u-(t+1)+1 := by omega
        unfold M
        grind
      refine ⟨by omega,?_⟩
      have dt : t < depth x u a := by simp only [depth,smaller_eq]; omega
      have low : r/s < t+1 := by unfold t at *; rw [smaller_eq] at dt ⊢; omega
      have := (Nat.div_lt_iff_lt_mul pos).mp low
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm t] at this
      omega
    · omega
  have e : support x a u s r = s*M-(r-s*t)*B := by
    unfold support M B t
    dsimp only
    split <;> simp_all only [Nat.mul_zero]
  rw [e]
  have := interpolate st f g
  omega

def triples (x y a b f g u : Nat) := kernel x (a+b) u+kernel y (x+f) u+kernel a (y+g) u
def externalSum (x y a b f g u : Nat) := kernel x b u+kernel y f u+kernel a g u
def rent (p : Bool) (x y a b f g : Nat) := coeff p a y*b+coeff p x a*f+coeff p y x*g

/-- Three necessary inequalities before testing the weighted bounds. -/
structure Candidate (p : Bool) (c d u x y a b f g : Nat) : Prop where
  ca : a+x+y=c
  db : b+f+g=d
  pos : 0 < b
  floor : critical p (c+d) u ≤ triples x y a b f g u
  inside : bill p c d ≤ base p c d u + rent p x y a b f g + 8*triples x y a b f g u
  outside : bill p c d ≤ base p c d u + rent p x y a b f g +
    8*(externalSum x y a b f g u + allowance c u)

private theorem single_support (x a u s b : Nat) {q r : Nat} (ps : 0 < s) (qr : q ≤ r) :
    s*kernel x (a+b) u+q*b ≤ support x a u s (r-q)+r*b := by
  have := support_le x a u s (r-q) b ps
  rw [Nat.sub_mul] at this
  have := Nat.mul_le_mul_right b qr
  omega

private theorem three_support (x y z a h j u s b f g d : Nat)
    {q t w r : Nat} (ps : 0 < s) (db : b+f+g=d) (pb : 0 < b)
    (qr : q ≤ r) (tr : t ≤ r) (wr : w ≤ r) :
    s*(kernel x (a+b) u+kernel y (h+f) u+kernel z (j+g) u)+(q*b+t*f+w*g) ≤
      q+r*(d-1)+support x (a+1) u s (r-q)+support y h u s (r-t)+support z j u s (r-w) := by
  have aa := single_support x (a+1) u s (b-1) ps qr
  rw [show a+1+(b-1)=a+b by omega,Nat.mul_sub,Nat.mul_one] at aa
  have bb := single_support y h u s f ps tr
  have cc := single_support z j u s g ps wr
  rw [show d-1=b-1+f+g by omega,Nat.mul_add r,Nat.mul_add r,Nat.mul_add s,Nat.mul_add s]
  omega

variable {p : Bool} {c d u x y a b f g code : Nat}

private theorem basic_case {r : Nat} (h : Candidate p c d u x y a b f g) :
    critical p (c+d) u ≤ 0+r*(d-1)+support x (a+1) u 1 (r-0)+support y x u 1 (r-0)+
      support a y u 1 (r-0) := by
  have e := three_support x y a a x y u 1 b f g d (by decide) h.db h.pos
    (Nat.zero_le r) (Nat.zero_le r) (Nat.zero_le r)
  have q := h.floor
  unfold triples at q
  simp only [Nat.zero_mul,Nat.one_mul] at e
  omega

private theorem paid_case {r s : Nat} (h : Candidate p c d u x y a b f g) (hs : 8 ≤ s)
    (qr : coeff p a y ≤ r) (tr : coeff p x a ≤ r) (wr : coeff p y x ≤ r) :
    bill p c d+(s-8)*critical p (c+d) u ≤
      coeff p a y+r*(d-1)+support x (a+1) u s (r-coeff p a y)+
      support y x u s (r-coeff p x a)+support a y u s (r-coeff p y x)+base p c d u+0 := by
  have e := three_support x y a a x y u s b f g d (by omega) h.db h.pos qr tr wr
  change s*triples x y a b f g u+rent p x y a b f g ≤ _ at e
  have cap := Nat.mul_le_mul_left (s-8) h.floor
  rw [Nat.sub_mul (n:=s) (m:=8) (k:=triples x y a b f g u)] at cap
  have := Nat.mul_le_mul_right (triples x y a b f g u) hs
  have := h.inside
  omega

private theorem out_case {r : Nat} (h : Candidate p c d u x y a b f g)
    (qr : coeff p a y ≤ r) (tr : coeff p x a ≤ r) (wr : coeff p y x ≤ r) :
    bill p c d ≤ coeff p a y+r*(d-1)+support x 1 u 8 (r-coeff p a y)+
      support y 0 u 8 (r-coeff p x a)+support a 0 u 8 (r-coeff p y x)+base p c d u+
      8*allowance c u := by
  have e := three_support x y a 0 0 0 u 8 b f g d (by decide) h.db h.pos qr tr wr
  simp only [Nat.zero_add] at e
  change 8*externalSum x y a b f g u+rent p x y a b f g ≤ _ at e
  have := h.outside
  omega

theorem price_false (h : Candidate p c d u x y a b f g) (ok : price p c d x y u code=true) :
    False := by
  have := h.ca
  unfold price at ok
  dsimp only at ok
  rw [show c-x-y=a by omega] at ok
  by_cases e : (code%8==1)=true
  · have z : (code%8==3)=false := by simp at e; simp [e]
    simp only [e,z,if_true,if_false,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.not_lt.mpr (basic_case h) ok.2
  by_cases z : (code%8==3)=true
  · have t : code%8=3 := by simpa using z
    simp only [t,show (3==1)=false by rfl,show (3==3)=true by rfl,show (3==4)=false by rfl,
      show (3==5)=false by rfl,show (3==6)=false by rfl,if_true,if_false,Bool.false_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    have r := out_case h ok.1.1 ok.1.2.1 ok.1.2.2
    rw [show 8-8=0 by rfl,Nat.zero_mul,Nat.add_zero] at ok
    exact Nat.not_lt.mpr r ok.2
  simp only [if_neg e,if_neg z,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.not_lt.mpr (paid_case h (by repeat' first | split | decide)
    ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

end Green24.Run
