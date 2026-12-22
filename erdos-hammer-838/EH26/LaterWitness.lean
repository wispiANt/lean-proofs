module

public import EH26.LaterSelect

/-! Every alarm produces a record with one representative per
old entrance key. Earlier triangles are constant on these keys. -/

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

theorem same_tri (ha : a < (k-1)*Z) {x y : Row}
    (hx : x ∈ rows g w) (hy : y ∈ rows g w)
    (e : codeAt g w h a y = codeAt g w h a x) {j : Nat} (hj : j < a) :
    triangle g hz j x = triangle g hz j y := by
  have u := (w.support _ (((base g hz).mixed w).valid _ hx).1).1
  have v := (w.support _ (((base g hz).mixed w).valid _ hy).1).1
  have f := key_hist (src g w h) w (i:=gate S a) hx hy e
  have eq := ((Slack.Slots.M S g (Clock.threshold S hz)).agreement _ _ (i:=gate S a) u v).mp f
  rw [gate,Nat.mul_div_cancel _ S.F.many] at eq
  have l := Observe.Machine.shrink (z:=x.1.1) (w:=y.1.1)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (Observe.block d) hj)) eq
  unfold triangle
  rw [Slack.Slots.uniform (x:=x.1.1) (y:=y.1.1) (S:=S) (g:=g) (v:=Clock.threshold S hz)
    u v (Nat.lt_trans hj ha) l]

theorem extend_pool {l m : Cells.Pool} {x : Observe.Trace} (sub : l ⊆ m)
    (v : volatile g w h a l x) : volatile g w h a m x := by
  obtain ⟨A,M,c,r⟩ := v
  exact ⟨A,M,fun t i hi p => (c t i hi p).imp_right fun z => sub z,r⟩

structure Eligible (a : Nat) (r : Later.Record Row) : Prop where
  small : (entries r).length ≤ cap k
  sub : entries r ⊆ rows g w
  nd : (entries r).Nodup
  kept : ∀ y ∈ entries r, (prune g w h p).erase y = false
  uniq : Unique (codeAt g w h a) (entries r)
  bad : volatile g w h a (pack g hz a (entries r)) r.1.1.1

theorem witness (ha : a < (k-1)*Z) (T : Law Row)
    (ht : Occurs (Dense.Layout.trees (s:=src g w h) w) T) (fail : alarm g w h p a T) :
    ∃ r, Eligible g w h p a r ∧ ∀ y ∈ entries r, ρ ≤ mass T y := by
  obtain ⟨x,hx,er,bad⟩ := of_decide_eq_true fail
  let xs := T.atoms.map Prod.fst
  let ys := xs.filter fun x => !(prune g w h p).erase x
  have m : x ∈ ys := by
    obtain ⟨v,hv⟩ := hx
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hv,rfl⟩,by simp [er]⟩
  obtain ⟨zs,s,n,u,c⟩ := choose (codeAt g w h a) x ys
  let r : Later.Record Row := (x,zs)
  have sub : entries r ⊆ ys := by
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ m) (fun t => s t)
  have inT : ∀ y ∈ ys, Occurs T y := by
    intro y hy
    obtain ⟨⟨z,b⟩,q,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact ⟨b,q⟩
  have kept : ∀ y ∈ entries r, (prune g w h p).erase y = false :=
    fun _ hy => by simpa using (List.mem_filter.mp (sub hy)).2
  have pop : ∀ y ∈ ys, y ∈ rows g w := fun _ hy => support ht (inT _ hy)
  have small : (entries r).length ≤ cap k := by
    apply Nat.le_trans (Geo.cover n (show x::zs ⊆ xs from fun _ h => (List.mem_filter.mp (sub h)).1))
    rw [show xs = T.atoms.map Prod.fst from rfl,List.length_map]
    exact (src g w h).few w _ true T ht
  refine ⟨r,⟨small,fun _ hy => pop _ (sub hy),n,kept,u,extend_pool g w h ?_ bad⟩,?_⟩
  · intro U hU
    obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hU
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
    obtain ⟨z,hz',e⟩ := c y hy
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr
      ⟨z,hz',(same_tri g w h ha (pop _ hy) (pop _ (sub hz')) e (List.mem_range.mp hi)).symm⟩⟩
  intro y hy
  obtain ⟨b,hb⟩ := inT _ (sub hy)
  exact Rat.le_trans ((prune g w h p).retained_mass ht hb (kept _ hy)) (atom_le _ _ hb)

end EH26.Later
