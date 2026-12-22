module

public import EH26.LawsTrack

/-! A fixed band or a uniform band crossed with the same population. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X Y A B : Type} {k d : Nat}

structure Layer (xs : List X) (Y : Type) (q : Nat) where
  ys : List Y
  pos : 0 < ys.length
  path : Y → X
  band : Y → Nat
  valid : ∀ y ∈ ys, path y ∈ xs ∧ band y < q
  count : ∀ y ∈ ys, ∀ f : X → Rat,
    total ys (fun z => if band z = band y then f (path z) else 0) = total xs f

namespace Layer
variable {xs : List X} {q : Nat} (v : Layer xs Y q)

def fixed (xs : List X) (pos : 0 < xs.length) (j : Nat) (hj : j < q) : Layer xs X q where
  ys := xs
  pos := pos
  path := id
  band _ := j
  valid _ h := ⟨h,hj⟩
  count _ _ _ := by simp

private theorem delta {is : List Nat} (nd : is.Nodup) {j : Nat} (hj : j ∈ is) (r : Rat) :
    total is (fun i => if i = j then r else 0) = r := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    rw [total]
    rcases List.mem_cons.mp hj with rfl|e
    · rw [if_pos rfl,total_eq _ _ (fun _ => 0)
        (fun y hy => if_neg (by intro p; subst y; contradiction)),total_const,Rat.mul_zero,Rat.add_zero]
    · rw [if_neg (by intro p; subst i; contradiction),ih t e,Rat.zero_add]

def bands (xs : List X) (pos : 0 < xs.length) (hq : 0 < q) : Layer xs (X × Nat) q where
  ys := grid xs (List.range q) Prod.mk
  pos := by rw [grid_len,List.length_range]; exact Nat.mul_pos pos hq
  path := Prod.fst
  band := Prod.snd
  valid := by
    intro y hy
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨hx,List.mem_range.mp hj⟩
  count := by
    intro y hy f
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [grid_sum]
    exact total_eq _ _ _ (fun z _ => delta List.nodup_range hj (f z))

theorem freq_eq [DecidableEq A] [DecidableEq B] (a : Y → A) (b : X → B) (y : Y)
    (hy : y ∈ v.ys)
    (eq : ∀ z ∈ v.ys, a z = a y ↔ v.band z = v.band y ∧ b (v.path z) = b (v.path y)) :
    freq v.ys a (a y) = freq xs b (b (v.path y)) := by
  unfold freq merge
  rw [← v.count y hy]
  apply total_eq
  intro z hz
  simp only [eq _ hz]
  split <;> split <;> grind

theorem prob_eq [DecidableEq A] [DecidableEq B] (a : Y → A) (b : X → B) (c : Y → Nat)
    (d : X → Nat) (y : Y) (hy : y ∈ v.ys)
    (eq : ∀ z ∈ v.ys, a z = a y ↔ v.band z = v.band y ∧ b (v.path z) = b (v.path y))
    (ce : ∀ z, v.band z = v.band y → c z = d (v.path z)) :
    prob v.ys a c y (c y) = prob xs b d (v.path y) (d (v.path y)) := by
  have h := v.freq_eq (pair a c) (pair b d) y hy (fun z hz => by
    simp only [pair,Prod.mk.injEq,eq z hz]
    by_cases u : v.band z = v.band y
    · simp [u,ce z u,ce y rfl]
    · simp [u])
  rw [prob,prob,v.freq_eq _ _ _ hy eq]
  exact congrArg (· / freq xs b (b (v.path y))) h
end Layer

namespace Source
variable (s : Source X k d) (w : s.Sample)
    (v : Layer w.xs Y s.F.q) (r : Bool)

def name (i : Nat) := code v.ys fun y =>
  (v.band y,s.record w r i (v.band y) (v.path y))

theorem names (i : Nat) {x y : Y} (hx : x ∈ v.ys) (hy : y ∈ v.ys) :
    s.name w v r i x = s.name w v r i y ↔ v.band x = v.band y ∧
    s.record w r i (v.band y) (v.path x) = s.record w r i (v.band y) (v.path y) := by
  rw [name,code_eq _ _ hx hy]
  simp only [Prod.mk.injEq]
  by_cases e : v.band x = v.band y <;> simp [e]

def script : Script Y where
  xs := v.ys
  pos := v.pos
  times := s.times
  sorted := s.sorted
  gate := code v.ys (fun y => (v.band y, s.entry r (v.path y).1))
  key := s.name w v r
  cell i y := s.answer i (v.band y) (v.path y)
  initial := by
    intro i hi x hx y hy e
    obtain ⟨b,u⟩ := (s.names w v r i hy hx).mp e
    rw [code_eq _ _ hy hx,Prod.mk.injEq]
    exact ⟨b,s.entry_eq w r hi (v.valid _ hy).1 (v.valid _ hx).1 u⟩
  grows := by
    intro i hi t ht lt x hx y hy e
    obtain ⟨b,u⟩ := (s.names w v r t hy hx).mp e
    obtain ⟨a,g⟩ := s.increasing w r hi ht lt (v.valid _ hy).1 (v.valid _ hx).1 u
    exact ⟨(s.names w v r i hy hx).mpr ⟨b,a⟩,by rw [b,g]⟩

theorem script_charge (i : Nat) {x : Y} (hx : x ∈ v.ys) :
    (s.script w v r).charge x i = s.factor w r (v.path x) (v.band x) i := by
  rw [← s.factor_eq w r _ _ (v.valid x hx).1]
  exact v.prob_eq (s.name w v r i) _ (fun y => s.answer i (v.band y) (v.path y)) _ _ hx
    (fun _ hy => s.names w v r i hy hx) (fun _ e => by simp only [e])

end Source
end EH26.Laws
