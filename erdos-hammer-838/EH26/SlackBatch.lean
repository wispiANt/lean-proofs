module

public import EH26.SlackRows

/-! A four-instant batch combines the question and both stages
of the intervention. Only the final instant can have a dense price. -/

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

theorem combine (hz : Occurs (law S G v m) z) {s l} (hs : s < m)
    (hl : l ≤ Param.cutoff d) :
    let i := 2*(beginAt d s+2*l)
    ∀ {w U : Rat} {is : List Nat}, Batches (D S G v z) (v (s+1)) is (post S G v z (i+4)) w U →
      Batches (D S G v z) (v (s+1)) (row S.F i ++ (row S.F (i+1) ++ (row S.F (i+2) ++
        (row S.F (i+3) ++ is)))) (post S G v z i) w
        (tax S G v z i * (tax S G v z (i+1) * (tax S G v z (i+2) * (tax S G v z (i+3)*U)))) := by
  intro i w U is h
  have a := advance (d:=d) hs
  unfold block at a
  let b := beginAt d s+2*l
  have q : b+1 < beginAt d m := by unfold b; omega
  have e : i = 2*b := rfl
  apply bundle hz (by omega) (even hz (by omega)) (padding hz (by omega) (ask hz hs hl)) _ _ h
  · rw [show i+2 = 2*(b+1) by omega]
    exact even hz (by omega)
  by_cases p : post S G v z i < v (s+1)
  · exact .inr (Rat.le_of_lt p)
  have r := odd hz hs hl
  dsimp only at r
  rw [if_neg p] at r
  left
  rw [show i+3 = 2*(b+1)+1 by omega]
  exact padding hz q r

theorem run (hz : Occurs (law S G v m) z) {s} (hs : s < m)
    (n l : Nat) (hl : l+n = Param.cutoff d+1) :
    let i := 2*(beginAt d s+2*l)
    Batches (D S G v z) (v (s+1)) (span S.F i (4*n+2))
      (post S G v z i) (post S G v z (2*beginAt d (s+1)))
      (prod (List.range' i (4*n+2)) (tax S G v z)) := by
  induction n generalizing l with
  | zero =>
    intro i
    have b := advance (d:=d) hs
    have a : beginAt d s+2*l < beginAt d m := by unfold block at b; omega
    have e : width S G v z (i+1) = 1 := by
      apply padding hz a
      rw [show l = Param.cutoff d+1 by omega]
      exact marker_action hz hs
    have r : 2*beginAt d (s+1) = i+2 := by
      unfold i beginAt block
      rw [Nat.succ_mul s]; omega
    have m₀ := Nat.mul_le_mul_left 2 a
    obtain ⟨p,q,f,_⟩ := charged hz (i:=i) (by unfold i; omega)
    obtain ⟨u,w,g,_⟩ := charged hz (i:=i+1) (by unfold i; omega)
    rw [r]
    have y := attach S G v z (i:=i+1) (a:=v (s+1)) u w (.inl e) g
      (Batches.done (x:=post S G v z (i+2)))
    have t := attach S G v z (i:=i) p q (.inl (even hz (Nat.le_of_lt a))) f y
    rw [show 4*0+2=0+1+1 by omega,head,head,List.range',List.range',prod,prod]
    simpa only [span,Nat.zero_mul,List.range',prod] using t
  | succ n ih =>
    intro i
    rw [show 4*(n+1)+2 = 4*n+2+1+1+1+1 by omega,head,head,head,head,List.range',
      List.range',List.range',List.range',prod,prod,prod,prod]
    apply combine hz hs (l:=l) (by omega)
    have w := ih (l+1) (by omega)
    dsimp only at w
    rw [show 2*(beginAt d s+2*(l+1)) = i+4 by unfold i; omega] at w
    exact w

end Slots
end EH26.Slack
