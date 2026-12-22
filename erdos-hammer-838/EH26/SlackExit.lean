module

public import EH26.SlackBefore

/-! The padded row has no split. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws EH25.Geo
open Geo.Words.Game.Marker Observe
open EH26.Dense (instant earlier Before)
open scoped Classical
variable {k d N a C : Nat} (S : Band.Source k d) (g : Provider S.F C)
    (v : Nat → Rat) (tag : Slots.tag S g v N)

theorem prefix_at (ha : a < N) (w : (source S g v N tag).Sample) :
    let i := finishTime S.F.q d a
    let s := source S g v N tag
    EH26.Dense.Early.End s i ∧ Before w a (EH26.Dense.Early.pre s w i) := by
  intro i s
  have hd := earlier (d:=d) ha
  have e : i+1 = (2*instant d a+1)*S.F.q := by
    unfold i finishTime
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) S.F.many)
  have u : i+1 ≤ 2*beginAt d N*S.F.q := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · refine ⟨List.range' (i+1) (2*beginAt d N*S.F.q-(i+1)),?_⟩
    change ((List.range N).map (inst S.F)).flatten = _
    rw [all_times]
    change _ = List.range i ++ ([i] ++ List.range' (i+1) (2*beginAt d N*S.F.q-(i+1)))
    rw [← List.append_assoc,← List.range_succ,List.range_eq_range',List.range_eq_range']
    have t := List.range'_append_1 (s:=0) (m:=i+1) (n:=2*beginAt d N*S.F.q-(i+1))
    rw [Nat.zero_add,Nat.add_sub_of_le u] at t
    exact t.symm
  apply EH26.Dense.Early.before w (N:=N) rfl ha (List.range' (i+1) S.F.q)
  · change (((List.range N).takeWhile (· != a+1)).map (inst S.F)).flatten = _
    rw [initial_range ha,all_times,EH26.Dense.next,e,Nat.mul_succ]
    have l : 2*instant d a + 2 = 2*instant d a+1+1 := by omega
    rw [l,Nat.succ_mul (2*instant d a+1),List.range_eq_range',List.range_eq_range',
      ← List.range'_append_1,Nat.zero_add]
  intro j hj x hx
  obtain ⟨r,b,rfl⟩ := List.mem_range'.mp hj
  let z := x.1.1
  have hz : Occurs (law S g v N) z := (w.support _ ((s.mixed w).valid x hx).1).1
  have h : (i+1+1*r)/S.F.q = 2*instant d a+1 := by
    rw [e,Nat.one_mul,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ S.F.many,
      Nat.div_eq_of_lt b,Nat.zero_add]
  let j := i+1+1*r
  have c : (turn S g v z (j/S.F.q)).cell (j%S.F.q) z.2 = 0 := by
    rw [show j/S.F.q = _ from h]
    obtain ⟨t,q⟩ := second hz hd (fun _ R => (R.cell (j%S.F.q) z.2 : Rat))
    have b' : 2*(Param.cutoff d+1) < block d := by unfold block; omega
    have o : instant d a % block d = 2*(Param.cutoff d+1) := (Observe.Clock.index a _ b').1
    have tt : (path S g v z (2*instant d a)).2.1.1 = instant d a := (time hz (Nat.le_of_lt hd)).1
    simp only [clock,state] at q
    rw [tt,o,if_pos rfl] at q
    have u' : ((turn S g v z (2*instant d a+1)).cell (j%S.F.q) z.2 : Rat) = 0 := by
      exact q.trans (by rfl)
    exact Rat.natCast_inj.mp (u'.trans (by rfl))
  change s.answer j x.2 x.1 = 0
  unfold Source.answer
  split
  · exact c
  rfl

end EH26.Slack.Slots
