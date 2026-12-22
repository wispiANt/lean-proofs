module

public import EH25.GeoScale

/-!
Finite posterior cutting with actual triangle observations. The list zs
is the light remainder. Heavier labels can join it in one exceptional
cell. No assumption on avoiding a particular finite family of lines.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane
open Erdos838.Core

structure Marker where
  a : Point
  b : Point
  c : Point

def Marker.region (m : Marker) := Triangle m.a m.b m.c

structure Assignment where
  pool : List Marker
  pick : Point → Marker

def Assignment.Valid (a : Assignment) (ys : List Point) (H : Nat) :=
  a.pool.length ≤ H*H ∧
  (∀ m ∈ a.pool, m.a ∈ ys ∧ m.b ∈ ys ∧ m.c ∈ ys) ∧
  ∀ y ∈ ys, a.pick y ∈ a.pool ∧ (a.pick y).region y

def emptyAssignment : Assignment := ⟨[],fun y => ⟨y,y,y⟩⟩

theorem label (ys : List Point) (H : Nat) (gen : Generators ys H) :
    ∃ a : Assignment, a.Valid ys H := by
  classical
  obtain ⟨vs,bound,inside,hull⟩ := gen ys (.refl _)
  by_cases e : vs = []
  · have empty : ∀ y, y ∉ ys := by
      intro y hy
      have h := hull y hy
      have af : Affine (fun _ => 0) := by intro t x y; dsimp only;grind
      have k := positive af (A:=fun x => x ∈ vs) (by simp [e]) y h
      exact Rat.lt_irrefl k
    exact ⟨emptyAssignment,by simp [Assignment.Valid,emptyAssignment,empty]⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ e
  let pool := grid vs vs (Marker.mk x)
  have choose (y : Point) : ∃ m : Marker, y ∈ ys → m ∈ pool ∧ m.region y := by
    by_cases hy : y ∈ ys
    · obtain ⟨b,hb,c,hc,t⟩ := triangle vs x hx y (hull y hy)
      exact ⟨⟨x,b,c⟩,fun _ => ⟨List.mem_flatMap.mpr
        ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,t⟩⟩
    · exact ⟨⟨y,y,y⟩,by simp [hy]⟩
  refine ⟨⟨pool,fun y => Classical.choose (choose y)⟩,?_,?_,
      fun y hy => Classical.choose_spec (choose y) hy⟩
  · change pool.length ≤ H*H
    unfold pool
    rw [grid_len]
    exact Nat.mul_le_mul bound bound
  · intro m hm
    obtain ⟨b,hb,w⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp w
    exact ⟨inside x hx,inside b hb,inside c hc⟩

open Classical in
noncomputable def observedCharge (a : Assignment) (μ : Point → Rat) (f : Line) (x : Point) :=
  if ∃ z, (a.pick x).region z ∧ f.val z = 0 then μ x else 0

theorem observed_le (ys : List Point) (μ : Point → Rat) (f : Line) (a : Assignment)
    (H : Nat) (valid : a.Valid ys H) (nn : ∀ y ∈ ys, 0 ≤ μ y) :
    total ys (observedCharge a μ f) ≤ charge μ f ys := by
  classical
  unfold charge
  split
  · apply total_le
    intro y hy
    unfold observedCharge
    split
    · exact Rat.le_refl
    · exact nn y hy
  · rename_i no
    have e : total ys (observedCharge a μ f) = total ys (fun _ => 0) := by
      apply total_eq
      intro y hy
      unfold observedCharge
      split
      · rename_i hit
        obtain ⟨z,hz,w⟩ := hit
        obtain ⟨l,c,r⟩ := valid.2.1 (a.pick y) (valid.2.2 y hy).1
        have t : Hull (fun v => v ∈ ys) z := by
          unfold Marker.region Triangle at hz
          apply flatten_hull _ hz
          intro v hv
          apply Hull.vertex
          rcases hv with rfl|rfl|rfl <;> assumption
        exact False.elim (no (fun avoid => avoid z t w))
      · rfl
    rw [e,total_const,Rat.mul_zero]
    exact Rat.le_refl

/-- A complete finite planar packet and marker estimate.
H=u+v. The parameters t and b set the decay and growth batches.
m=(s+1)^2 controls the discarded mass, b*r the number of packets.
All cardinalities are natural, all weights rational. -/
theorem markers (xs : List Point) (μ : Point → Rat)
    (u v L t s b r : Nat) (ε T : Rat)
    (cups : Budget xs .cup u) (caps : Budget xs .cap v)
    (labels : xs.length+1 ≤ 2^L)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ T)
    (he : 0 ≤ ε) (ue : ε ≤ 1) (ht : 0 < T)
    (decayBatch : 1 ≤ (t:Rat)*ε) (length : t*(L+L+1) ≤ s)
    (growthSmall : ((u+v:Nat):Rat)*ε ≤ 1)
    (growthBatch : 2*(b:Rat)*(((u+v:Nat):Rat)*ε) ≤ 1)
    (capacity : total xs μ ≤ ((b*r:Nat):Rat)*T) :
    ∃ ps : List (List Point), ∃ zs, ∃ a : List Point → Assignment,
      xs.Perm (ps.flatten++zs) ∧
      total zs μ ≤ (((s+1)*(s+1):Nat):Rat)*T ∧
      ps.length ≤ b*r ∧
      (∀ ys ∈ ps, T ≤ total ys μ ∧ total ys μ ≤ 2*T ∧ (a ys).Valid ys (u+v)) ∧
      ∀ f : Line, total ps (fun ys => total ys (observedCharge (a ys) μ f)) ≤
        total xs (onMass μ f) + 4*T*((r+(L+L+1):Nat):Rat) := by
  classical
  have gen := generators cups caps
  obtain ⟨ps,zs,perm,left,good,bound,contacts⟩ := cutting xs μ ε T s (u+v) he ue ht
    (sample_room xs.length L t s ε he ue decayBatch length labels) light gen
  have cap : ps.length ≤ b*r :=
    Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right (Rat.le_trans bound capacity) ht)
  have sub (ys : List Point) (hy : ys ∈ ps) (y : Point) (h : y ∈ ys) : y ∈ xs :=
    perm.mem_iff.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨ys,hy,h⟩))
  have choose (ys : List Point) : ∃ a : Assignment, ys ∈ ps → a.Valid ys (u+v) := by
    by_cases hy : ys ∈ ps
    · have sg : Generators ys (u+v) := by
        intro vs sv
        have vsub : vs.Sublist (ps.flatten++zs) :=
          sv.trans (List.sublist_append_of_sublist_left (List.sublist_flatten_of_mem hy))
        obtain ⟨ws,e,w⟩ := List.exists_perm_sublist vsub perm.symm
        obtain ⟨us,l,i,g⟩ := gen ws w
        exact ⟨us,l,fun p hp => e.mem_iff.mp (i p hp),fun p hp => g p (e.mem_iff.mpr hp)⟩
      obtain ⟨a,va⟩ := label ys (u+v) sg
      exact ⟨a,fun _ => va⟩
    · exact ⟨emptyAssignment,by simp [hy]⟩
  let a := fun ys => Classical.choose (choose ys)
  have valid (ys : List Point) (hy : ys ∈ ps) : (a ys).Valid ys (u+v) :=
    Classical.choose_spec (choose ys) hy
  refine ⟨ps,zs,a,perm,left,cap,
    fun ys hy => ⟨(good ys hy).1,(good ys hy).2,valid ys hy⟩,?_⟩
  intro f
  obtain ⟨k,exp,contact⟩ := contacts f
  have le := count_limit xs.length L k ps.length b r _ (Rat.mul_nonneg Rat.natCast_nonneg he)
    growthSmall growthBatch cap labels exp
  have loss := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le)
    (show 0 ≤ 4*T by grind)
  apply Rat.le_trans (b := total ps (charge μ f))
  · apply total_le
    intro ys hy
    exact observed_le ys μ f _ _ (valid ys hy) (fun y h => (light y (sub ys hy y h)).1)
  · grind

end EH25.Geo.Cutting
