module

public import EH26.LaterWitness

/-! The fixed-census comparison. The number of marked records is
bounded in each realized old tree. There is no register-volume loss. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process Laws Laws.Source EH25.Geo
open Packets
open EH25.Opt (cap)
open Cells.Scale (dyad cost width)
open scoped Classical
variable {k d C G Z a : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C) (w : (base g hz).Sample)
    (h : Ready k G d hz) (p : 0 < ρ)

open Geo.Words.Game.Marker (flag_hit flag_nn)

theorem recognize (ha : a < (k-1)*Z) (T : Law Row) (r : Later.Record Row)
    (ok : Eligible g w h p a r) (m : ∀ y ∈ entries r, Occurs T y) :
    1 ≤ hit g w h a (T,r.1) := by
  have t := (blueprint g w h).screened g p w (busy g hz) (ok.kept _ List.mem_cons_self)
  have b : pack g hz a (entries r) ⊆ Packets.pool g hz a T := by
    intro U hU
    obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp hU
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u
    exact pool_mem g (List.mem_range.mp hi) (m y hy)
  simp only [hit,Packets.key]
  erw [if_pos (enabled g ha t.2.2),score,flag_hit (extend_pool g w h b ok.bad)]
  exact Rat.le_refl

theorem risk (ha : a < (k-1)*Z) (pos : 0 < a) (u : ρ ≤ 1) :
    ρ^(cap k) * amount g w h p a ≤ dyad (bits k G d hz a)^(cap k) *
      ((budget (cap k):Rat) * oldRisk g w h a) := by
  let N := Dense.Layout.trees (s:=src g w h) w
  let O := (old g w).trees
  let f (T : Law Row) (y : Row) := hit g w h a (T,y)
  have nnf : ∀ T y, 0 ≤ f T y := by
    intro T y
    unfold f hit
    split
    · exact flag_nn _
    exact Rat.le_refl
  apply Later.transfer (Q:=Eligible g w h p a) (xs:=rows g w)
    N O f (alarm g w h p a) (Rat.le_of_lt p) u (Cells.Scale.one _) nnf
    ((base g hz).few w _ true) (fun _ q => q.small) (fun _ q => q.sub)
    (witness g w h p ha) (recognize g w h p ha)
  intro r q
  let m := ((base g hz).mixed w).pos
  have b := packet g w h p ha pos (P:=fun x => x ∈ entries r) q.kept q.uniq
    (entries r) (Nat.succ_pos _) q.nd (fun _ t => t) q.sub q.sub m m r.1
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr m)
  rw [← Rat.mul_assoc,Rat.mul_comm _ (dyad _ ^ _),Rat.mul_assoc]
  exact b

end EH26.Later
