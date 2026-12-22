module

public import EH26.Response62Program
public import EH26.Response62Support

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Response62
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49
open Cell48 hiding join
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open Seed48 hiding dot join
open Seed48 (dot)
open scoped Classical
open Syntax60 Erdos838.Sweep
open Matrix54 (slot slot_ok)
open Initial54 (skipN matchQ existsTuple atSlots)
open Start61 (graph graph_iff factorTerm factor_ok graphFor graphFor_iff terms setup specs Good Valid Common Regular)
open Move55 (join joined skip_ok raised_ok Xterm extendZ sub allRows quotient positive small)
open Transition56 (sub_iff all_iff quotient_iff positive_iff small_iff)
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)

local notation "ν" => valuation U
variable {wd : Nat}
open AtlasVisit56 (colAt listAt listAt_slots site world_base)
variable (M : Type) [Lean.Grind.IntModule M] [LT M] (p : Input C U M)
  (base : Fin C.m → Scalar U)
local notation "env" => read [p.tape (p.loc 0)]
local notation "gm" => game C U base M p

theorem response (width : Nat) :
    Start61.Response C U M p base width (source C) (transitions C) := by
  intro f g pre i hi allow y hy packed old regular common extra pass n le r lt
  have links := sites C U _ _ _ _ extra
  let pos (j : Nat) : Fin p.xs.length :=
    if h : j < p.xs.length then ⟨p.rankPos j,(p.get j h).choose⟩ else ⟨0,p.pos⟩
  have get (j : Nat) (h : j < p.xs.length) : p.xs.get (pos j) = p.loc j := by
    simpa only [pos,dif_pos h] using (p.get j h).choose_spec
  have prior (j : Nat) (h : j < i) : before C.l.back (pos j).val (pos i).val := by
    simpa only [pos,dif_pos hi,dif_pos (Nat.lt_trans h hi)] using p.order i hi j h
  let z : Nat → Fin p.xs.length
    | 0 => pos (i-1)
    | j+1 => pos (r j)
  let pred := !decide (i = 0)
  have legalZ : legal C.l.back pred n (pos i) z :=
    ⟨fun h => prior _ (by simp [pred] at h; omega), fun j hj => prior _ (lt j hj)⟩
  have agree (k : Fin p.xs.length) : Agree C U (read [p.tape (p.xs.get k)]) env := by
    have h := links k (pos 0)
    rw [get 0 p.pos] at h
    exact h
  have mem : test (C.region (!pred))
      (read [p.tape (p.xs.get (if pred then z 0 else pos i))]) y.1.1 := by
    have ix : (if pred then z 0 else pos i) = pos (i-1) := by
      by_cases h : i = 0 <;> simp [pred,h,z]
    rw [ix,get _ (by omega)]
    simp only [pred,Bool.not_not]
    exact hy.2.1
  let k := if pred then z 0 else pos i
  have ly : y.1.1.length = C.d := hy.1.1
  have mat : ∀ j, test (C.matrix j) (read [p.tape (p.xs.get k)]) (y.1.2 j::y.1.1) :=
    fun j => ((agree k).matrix j _ ly _).mpr (hy.1.2.1.1 j)
  have rd := readAt_of_regular C U _ ly _ (regular.1.2.1 k) (!pred) mem y.1.2 mat
  have len : ((gm).q y).length = C.size := by
    simp [game,proposed,Forward56.valuesOf,Cert.size]
  have hin : Valued.eval ν (Forward56.bindWorld (world (Value55.data p.xs p.tape g))
      y.1.1 (.base ()) [k]) (pointTest C (!pred) C.recipe.oldCommon) := by
    simp only [Valued.eval,Forward56.bindWorld,world_base,AtlasVisit56.site,packed,← old]
    apply (pointTest_iff C U (!pred) _ _ ly pre _ _ len).mpr
    exact ⟨y.1.2,y.2,mem,mat,fun j => ((agree k).basis _ _).mpr (hy.2.2 j),
      (agree k).value_eq _ ly _ _⟩
  obtain ⟨u,res⟩ := decode C U _ _ _ _ pass (pos i) pred n le z legalZ _ ly hin
  refine ⟨u,fun b hb => ?_⟩
  obtain ⟨out,sz,offer,prot⟩ := res b (by
    rw [Function.comp_apply,get i hi,p.inv i hi,allow]; exact hb)
  simp only [Valued.eval,Forward56.bindWorld,world_base,atoms,Function.comp_apply,
    get i hi,p.inv i hi] at offer
  let off := C.alt (f i) b
  let data := site g p.xs (pos i)
  have reg := regular.1.2.1 (pos i)
  have vi := regular.2.1 (pos i)
  have ci := common (pos i)
  have ai := agree (pos i)
  rw [get i hi] at reg vi ci ai
  obtain ⟨t',β,cell',good,names,q,span,_,positive,val⟩ :=
    (option_iff C U _ ly u _ sz data off _ b (colAt data off _) (fun _ => rfl)
      (listAt data (off+C.layout.dim b) C.size) (by simp [listAt])
      (listAt_slots _ _ _) reg vi base ci).mp offer
  have fr := Start61.frame_of_cell C U reg vi ci false sz cell' good.1
  have rd' := readAt_of_regular C U _ sz _ reg false cell' t' good.1
  have dataEq : data = Valued.coordinate (packet C U M p g i) := by
    simp only [data,AtlasVisit56.site,packet,get i hi]
  refine ⟨((out,t'),β),⟨ai.transport fr,?_,fun j => (ai.basis _ _).mp (names j)⟩,
    ⟨span,?_⟩,?_,?_,fun j hj => ?_⟩
  · simpa only [Nat.add_sub_cancel,Nat.succ_ne_zero,decide_false] using! cell'
  · rw [ai.forward] at positive
    exact positive
  · rw [ai.forward,dataEq] at val
    exact val
  · rw [ai.value_eq _ sz,dataEq] at q
    exact q
  · let h := z (j+1)
    have hr := Nat.lt_trans (lt j hj) hi
    have atH : p.xs.get h = p.loc (r j) := get _ hr
    have safe := prot j hj
    simp only [Valued.eval,Forward56.bindWorld,world_base,atoms,Function.comp_apply] at safe
    let c := f (p.rank (p.xs.get h))
    have outLink := links (pos i) h
    rw [get i hi] at outLink
    have nz (a) : rowScale C U (read [p.tape (p.xs.get h)]) t' c a ≠ 0 := by
      rw [← outLink.scale]
      exact Lean.Grind.Preorder.ne_of_gt ((good.2.1 c).2 a)
    have ans := (safe_iff C U _ ly u _ sz (site g p.xs h) C.offset _ c
      (colAt _ _ _) (fun _ => rfl) y.1.2 t' ((links k h).named ly rd)
      (outLink.named sz rd') nz).mp safe
    rw [(agree h).forward,(agree h).write] at ans
    unfold c at ans
    rw [atH,p.inv _ hr] at ans
    exact ans

end EH26.Frame.Response62
