module

public import EH26.SlackClock

/-! The paired clock checks the threshold before the intervention. -/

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

theorem inactive (s : State S.F Observe.Clock) :
    ((clock S G v).action s).first.active = S.F.q := by
  simp only [clock]
  split
  · rfl
  split
  · rfl
  split
  · split
    · rfl
    unfold choose
    split
    · split
      · split <;> rfl
      rfl
    rfl
  rfl

theorem even (hz : Occurs (law S G v m) z) {i} (h : i ≤ beginAt d m) :
    width S G v z (2*i) = 1 := by
  rw [width,first hz h,inactive,if_neg (Nat.lt_irrefl _)]

theorem padding (hz : Occurs (law S G v m) z) {i} (h : i < beginAt d m)
    {Y : Type} {f : Point → Y} (q : (clock S G v).action (state S G v z i) = .side Y f) :
    width S G v z (2*i+1) = 1 := by
  obtain ⟨j,e⟩ := second hz h (fun _ T =>
    if T.active < S.F.q then T.C.width z.2 else 1)
  unfold width
  rw [e]
  have a : ∀ B : Action (state S G v z i).1 C, B = .side Y f →
      (if (B.second j).active < S.F.q then (B.second j).C.width z.2 else 1) = 1 := by
    intro B b
    subst B
    rw [if_neg (show ¬ ((Action.side Y f : Action (state S G v z i).1 C).second j).active <
      S.F.q from Nat.lt_irrefl _)]
  exact a _ q

theorem ask (hz : Occurs (law S G v m) z) {s l : Nat} (hs : s < m) (hl : l ≤ Param.cutoff d) :
    let i := beginAt d s+2*l
    (clock S G v).action (state S G v z i) =
      .side Bool (question (state S G v z i).1 (v (s+1))) := by
  intro i
  have b := advance (d:=d) hs
  have a : 2*l < block d := by unfold block; omega
  obtain ⟨r,q⟩ := index s _ a
  have e : (state S G v z i).2.1 = i := (time hz (i:=i) (by unfold i; omega)).1
  have ne : 2*l ≠ 2*(Param.cutoff d+1) := by omega
  simp only [clock,e]
  unfold i
  rw [r,q,if_neg ne,Nat.mul_mod_right,if_pos rfl]

theorem answer (hz : Occurs (law S G v m) z) {s l : Nat} (hs : s < m)
    (hl : l ≤ Param.cutoff d) :
    let i := beginAt d s+2*l
    (state S G v z (i+1)).2.2 = true ↔ post S G v z (2*i) < v (s+1) := by
  intro i
  have b := advance (d:=d) hs
  have a : 2*l < block d := by unfold block; omega
  obtain ⟨_,q⟩ := index s _ a
  have lt : i < beginAt d m := by unfold i; omega
  obtain ⟨j,hj,w,_⟩ := (M S G v).answered hz (show 2*i < 2*beginAt d m by omega)
  obtain ⟨r,_,u,_⟩ := (M S G v).answered hz (show 2*i+1 < 2*beginAt d m by omega)
  let P := (state S G v z i).1
  let T := Stage.plain P (question P (v (s+1)))
  have h : turn S G v z (2*i) = T := by rw [first hz (Nat.le_of_lt lt),ask hz hs hl]; rfl
  have hx := (M S G v).label hz (2*i+1)
  rw [w,Machine.step] at hx
  change z.2 ∈ ((turn S G v z (2*i)).after j).xs at hx
  change Occurs (turn S G v z (2*i)).law j at hj
  rw [h] at hx hj
  have e := time hz (Nat.le_of_lt lt)
  have t : (state S G v z (i+1)).2.2 = negative P (v (s+1)) j := by
    unfold state path
    unfold path at e
    rw [Nat.mul_succ,u,w,both (G:=G) (v:=v) _ e.2,e.1]
    change negative P (v (i/block d+1)) j = _
    rw [show i / block d = s from q]
  rw [t,negative,decide_eq_true_eq]
  refine ⟨?_,fun m => ⟨_,hx,m⟩⟩
  rintro ⟨x,m,neg⟩
  change x ∈ (T.after j).xs at m
  obtain ⟨y,hy,rfl⟩ := (in_image ..).mp hj
  erw [T.next hy] at m hx
  have eq : question P (v (s+1)) x = question P (v (s+1)) z.2 :=
    ((T.C.mem hy).mp m).2.trans ((T.C.mem hy).mp hx).2.symm
  simp only [question,decide_eq_decide] at eq
  exact Rat.not_le.mp fun r => Rat.not_le.mpr neg (eq.mpr r)

theorem odd (hz : Occurs (law S G v m) z) {s l} (hs : s < m) (hl : l ≤ Param.cutoff d) :
    let i := beginAt d s+2*l
    let P := (state S G v z (i+1)).1
    (clock S G v).action (state S G v z (i+1)) =
      if post S G v z (2*i) < v (s+1) then
        if l = Param.cutoff d then .side Point id
        else choose G P
      else .side Unit (fun _ => ()) := by
  intro i P
  have a := advance (d:=d) hs
  have b : 2*l+1 < block d := by unfold block; omega
  have t : (state S G v z (i+1)).2.1 = i+1 := (time hz (i:=i+1) (by unfold i; omega)).1
  have r : (i+1)%block d = 2*l+1 := (index s _ b).1
  have ne : 2*l+1 ≠ 2*(Param.cutoff d+1) := by omega
  have ne' : (2*l+1)%2 ≠ 0 := by omega
  have e : 2*l+1 = 2*Param.cutoff d+1 ↔ l = Param.cutoff d := by omega
  have f := answer hz hs hl
  change (state S G v z (i+1)).2.2 = true ↔ post S G v z (2*i) < v (s+1) at f
  simp only [clock,t,r,if_neg ne,if_neg ne',e,f]
  rfl

end Slots
end EH26.Slack
