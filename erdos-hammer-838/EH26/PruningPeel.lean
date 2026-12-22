module

public import EH26.PruningMarginal

/-! Earlier triangles are determined on the distinguished prefix.
Remove all its continuations and put back the distinguished path. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid (vectors largest)
open Slack.Slots
open Observe (beginAt)
open scoped Classical
variable {k d C G Z i a b : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C)
open Geo.Words.Game Geo.Words.Game.Marker
variable (w : (base g hz).Sample)
variable (h : Ready k G d hz) (p : 0 < ρ)
open Dense (charge Layout Album)
open Cells.Scale (dyad cost width bits)
open Registers.Process
open Dense.Early (pre End last_key)
open Dense (visible)

abbrev ts (a : Nat) := Dense.Early.pre (base g hz) w (gate S a)

theorem stop (ha : a < (k-1)*Z) : End (base g hz) (gate S a) :=
  Dense.Early.end_of_mem (all_times S.F ((k-1)*Z)) (gate_time g ha)

theorem matching {x y : Row} (ha : a < (k-1)*Z)
    (hx : x ∈ ((base g hz).mixed w).ys) (hy : y ∈ ((base g hz).mixed w).ys)
    (e : Process.agrees (ts g w a) x y = true) {j : Nat} (hj : j < a) :
    triangle g hz j x = triangle g hz j y := by
  have m := (last_key _ w (stop g ha) hx hy).mp e
  have u := (w.support _ (((base g hz).mixed w).valid _ hx).1).1
  have v := (w.support _ (((base g hz).mixed w).valid _ hy).1).1
  have f : (base g hz).hist (gate S a) x.1.1 = (base g hz).hist (gate S a) y.1.1 :=
    congrArg Prod.fst m.2.1.symm
  have eq := ((M S g (Clock.threshold S hz)).agreement _ _ (i:=gate S a) u v).mp f
  rw [gate,Nat.mul_div_cancel _ S.F.many] at eq
  have l := Observe.Machine.shrink (z:=x.1.1) (w:=y.1.1)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (Observe.block d) hj)) eq
  unfold triangle
  rw [Slack.Slots.uniform (x:=x.1.1) (y:=y.1.1) (S:=S) (g:=g) (v:=Clock.threshold S hz) u v (Nat.lt_trans hj ha) l]

def pack (hz : 0 < Z) (a : Nat) (xs : List Row) :=
  EH25.Geo.grid (List.range a) xs (triangle g hz)

def peeled (a : Nat) (T : Law Row) (x : Row) :=
  pack g hz a (x :: Dense.Album.others (ts g w a) T x)

theorem read_peel (T : Law Row) (x : Row) (U : Triangle) :
    U ∈ peeled g w a T x ↔ ∃ j < a, ∃ y, (y=x ∨ Occurs T y ∧ Process.agrees (ts g w a) x y ≠ true)
      ∧ triangle g hz j y = U := by
  simp only [peeled,pack,grid,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_cons,
    Dense.Album.other]

theorem accessible (ha : a < (k-1)*Z) {T : Law Row} (ht : Occurs (old g w).trees T)
    {x : Row} (hx : Occurs T x) (U : Triangle) :
    U ∈ peeled g w a T x ↔ U ∈ pool g hz a T := by
  rw [read_peel]
  constructor
  · rintro ⟨j,hj,y,hy,rfl⟩
    exact pool_mem g hj (hy.elim (fun e => e.symm ▸ hx) And.left)
  intro h
  obtain ⟨j,hj,e⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
  obtain ⟨⟨x',r⟩,m,rfl⟩ := List.mem_map.mp hy
  have v : Occurs T x' := ⟨r,m⟩
  refine ⟨j,List.mem_range.mp hj,?_⟩
  by_cases same : Process.agrees (ts g w a) x x' = true
  · exact ⟨x,Or.inl rfl,matching g w ha (support ht hx) (support ht v) same (List.mem_range.mp hj)⟩
  exact ⟨x',Or.inr ⟨v,same⟩,rfl⟩

theorem ext_past {T U : Law Row} {x : Row}
    (e : ∀ y, Process.agrees (ts g w a) x y ≠ true → (Occurs T y ↔ Occurs U y)) (l : Triangle) :
    l ∈ peeled g w a T x ↔ l ∈ peeled g w a U x := by
  have v (y) : (Occurs T y ∧ Process.agrees (ts g w a) x y ≠ true) ↔
      (Occurs U y ∧ Process.agrees (ts g w a) x y ≠ true) :=
    ⟨fun ⟨j,k⟩ => ⟨(e y k).mp j,k⟩,fun ⟨j,k⟩ => ⟨(e y k).mpr j,k⟩⟩
  simp only [read_peel,v]

theorem own_past {T : Law Row} {x y : Row} (ha : a < (k-1)*Z)
    (hx : x ∈ ((base g hz).mixed w).ys) (hy : y ∈ ((base g hz).mixed w).ys)
    (e : Process.agrees (ts g w a) x y = true) (l : Triangle) :
    l ∈ peeled g w a T x ↔ l ∈ peeled g w a T y := by
  have u (z) : Process.agrees (ts g w a) x z = Process.agrees (ts g w a) y z := by
    apply Bool.eq_iff_iff.mpr
    unfold Process.agrees
    rw [List.all_eq_true,List.all_eq_true]
    have f (t) (ht : t ∈ ts g w a) : t.take x = t.take y :=
      beq_iff_eq.mp (List.all_eq_true.mp e t ht)
    exact ⟨fun v t ht => by rw [← f t ht]; exact v t ht,
      fun v t ht => by rw [f t ht]; exact v t ht⟩
  simp only [read_peel,u]
  constructor
  · rintro ⟨j,hj,z,hz',rfl⟩
    rcases hz' with rfl|r
    · exact ⟨j,hj,y,Or.inl rfl,(matching g w ha hx hy e hj).symm⟩
    exact ⟨j,hj,z,Or.inr r,rfl⟩
  rintro ⟨j,hj,z,hz',rfl⟩
  rcases hz' with rfl|r
  · exact ⟨j,hj,x,Or.inl rfl,matching g w ha hx hy e hj⟩
  exact ⟨j,hj,z,Or.inr r,rfl⟩

end EH26.Packets
