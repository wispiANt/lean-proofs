module

public import EH26.SlackReach

/-! Pricing register rows at paired instants. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

variable {C : Nat}

namespace Slots
variable {S : Source k d} {G : Provider S.F C} {v : Nat → Rat} {m : Nat} {z : Trace}
open Observe.Clock (index advance)

open Observe.Clock (row span head)
open Laws (Batches)

variable (S G v z)
def D (i : Nat) := (M S G v).charge (initial S.F) i z


theorem read {i a} (h : a ∈ row S.F i) :
    ∃ r < S.F.q, a = i*S.F.q+r ∧
    D S G v z a = (turn S G v z i).price r z.2 := by
  obtain ⟨r,b,rfl⟩ := List.mem_range'.mp h
  refine ⟨r,b,by rw [Nat.one_mul],?_⟩
  rw [Nat.one_mul,Nat.mul_comm,Nat.add_comm]
  unfold D Machine.charge
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,Nat.add_mul_div_left _ _ S.F.many,
    Nat.div_eq_of_lt b,Nat.zero_add]
  rfl

theorem attach {i : Nat} {a x y w u U : Rat} {is : List Nat}
    (p : 0 < u) (b : u ≤ 1)
    (pre : width S G v z i = 1 ∨ x ≤ a)
    (pay : y*width S G v z i*u = x)
    (tail : Batches (D S G v z) a is y w U) :
    Batches (D S G v z) a (row S.F i++is) x w (u*U) := by
  let T := turn S G v z i
  let j := i*S.F.q + T.active
  have single (k) (hk : k ∈ row S.F i) (e : k ≠ j) : D S G v z k = 1 := by
    obtain ⟨r,_,q,h⟩ := read S G v z hk
    rw [h,Stage.price,if_neg (fun eq => e (q.trans (congrArg (i*S.F.q+·) eq)))]
  apply extend _ j _ single _ p b pre pay tail
  · exact List.nodup_range' 1
  by_cases l : T.active < S.F.q
  · have m : j ∈ row S.F i := List.mem_range'.mpr ⟨T.active,l,by simp [j]⟩
    obtain ⟨r,_,q,h⟩ := read S G v z m
    refine .inl ⟨m,?_⟩
    rw [h,Stage.price,if_pos (Nat.add_left_cancel q.symm)]
    rw [width,if_pos (show (turn S G v z i).active < S.F.q from l)]
  refine .inr ⟨if_neg l,?_⟩
  intro k hk
  obtain ⟨r,hr,q,_⟩ := read S G v z hk
  exact single k hk (by unfold j; omega)

variable {S G v z}

theorem skip {i : Nat} {a x w U : Rat} {is : List Nat}
    (e : width S G v z i = 1) (h : Batches (D S G v z) a is x w U) :
    Batches (D S G v z) a (row S.F i++is) x w U := by
  have q := attach S G v z (i:=i) (show (0:Rat) < 1 by decide)
    Rat.le_refl (.inl e) (by rw [e,Rat.mul_one,Rat.mul_one]) h
  rwa [Rat.one_mul] at q

private theorem mul_unit {p q : Rat} (u : 0 < q) (b : p ≤ 1) (c : q ≤ 1) : p*q ≤ 1 := by
  simpa using mul_le b c (Rat.le_of_lt u) (show (0:Rat) ≤ 1 by decide)

theorem bundle (hz : Occurs (law S G v m) z) {i} (hi : i+3 < 2*beginAt d m)
    (w0 : width S G v z i = 1) (w1 : width S G v z (i+1) = 1)
    (w2 : width S G v z (i+2) = 1) {a : Rat}
    (pre : width S G v z (i+3) = 1 ∨ post S G v z i ≤ a)
    {w U : Rat} {is : List Nat} (h : Batches (D S G v z) a is (post S G v z (i+4)) w U) :
    Batches (D S G v z) a (row S.F i ++ (row S.F (i+1) ++ (row S.F (i+2) ++
      (row S.F (i+3) ++ is)))) (post S G v z i) w
      (tax S G v z i * (tax S G v z (i+1) * (tax S G v z (i+2) * (tax S G v z (i+3)*U)))) := by
  obtain ⟨p,q,e,_⟩ := charged hz (i:=i) (by omega)
  obtain ⟨r,s,f,_⟩ := charged hz (i:=i+1) (by omega)
  obtain ⟨t,u,g,_⟩ := charged hz (i:=i+2) (by omega)
  obtain ⟨l,b,k,_⟩ := charged hz hi
  rw [w0,Rat.mul_one] at e
  rw [w1,Rat.mul_one] at f
  rw [w2,Rat.mul_one] at g
  apply skip w0
  apply skip w1
  apply skip w2
  rw [← Rat.mul_assoc,← Rat.mul_assoc,← Rat.mul_assoc]
  apply attach S G v z (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p r) t) l)
    (mul_unit l (mul_unit t (mul_unit r q s) u) b) pre _ h
  rw [← e,← f,← g,← k]
  grind

end Slots
end EH26.Slack
