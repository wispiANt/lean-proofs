module

public import EH26.LawsOdds

/-! A growing transcript, presented as a draw and a split per instant.
The probability identity uses actual compiled prefix products. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type}

theorem agree_append (ts us : List (Test X)) (x y : X) :
    Process.agrees (ts++us) x y = true ↔
    Process.agrees ts x y = true ∧ Process.agrees us x y = true := by
  simp [Process.agrees]

theorem count_pool {A : Type} [DecidableEq A] (ts : List (Test X)) (xs : List X) (x : X)
    (a : X → A) (eq : ∀ y ∈ xs, Process.agrees ts x y = true ↔ a y = a x) :
    ((pool ts xs x).length:Rat) = freq xs a (a x) := by
  rw [freq_len]
  congr 2
  apply List.filter_congr
  intro y hy
  exact Bool.eq_iff_iff.mpr (by simp [eq y hy])

structure Script (X : Type) where
  xs : List X
  pos : 0 < xs.length
  times : List Nat
  sorted : times.Pairwise (· < ·)
  gate : X → Nat
  key : Nat → X → Nat
  cell : Nat → X → Nat
  initial : ∀ i ∈ times, ∀ x ∈ xs, ∀ y ∈ xs, key i y = key i x → gate y = gate x
  grows : ∀ i ∈ times, ∀ j ∈ times, i < j → ∀ x ∈ xs, ∀ y ∈ xs,
    key j y = key j x → key i y = key i x ∧ cell i y = cell i x

namespace Script
variable (D : Script X)

def ask (i : Nat) := tests D.xs false (D.key i)
def split (i : Nat) := tests D.xs true (D.cell i)
def step (i : Nat) := D.ask i ++ D.split i
def run (is : List Nat) := is.flatMap D.step
def pre (is : List Nat) := tests D.xs false D.gate ++ D.run is
def charge (x : X) (i : Nat) := prob D.xs (D.key i) (D.cell i) x (D.cell i x)

theorem run_append (is js : List Nat) :
    D.run (is++js) = D.run is ++ D.run js := List.flatMap_append

theorem pre_append (is js : List Nat) :
    D.pre (is++js) = D.pre is ++ D.run js := by rw [pre,pre,D.run_append,List.append_assoc]

theorem inlet {is js : List Nat} {i : Nat} (clock : D.times = is++i::js)
    {x y : X} (hx : x ∈ D.xs) (hy : y ∈ D.xs) :
    Process.agrees (D.pre is ++ D.ask i) x y = true ↔ D.key i y = D.key i x := by
  rw [agree_append,ask,reads _ _ _ hx hy]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  have hi : i ∈ D.times := by simp [clock]
  rw [pre,agree_append,reads _ _ _ hx hy]
  refine ⟨D.initial _ hi x hx y hy e,?_⟩
  have ord := List.pairwise_append.mp (clock ▸ D.sorted :
    (is++i::js).Pairwise (· < ·))
  unfold run Process.agrees
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨j,hj,u⟩ := List.mem_flatMap.mp ht
  obtain ⟨p,q⟩ := D.grows j (by simp [clock,hj]) i hi
    (ord.2.2 j hj i List.mem_cons_self) x hx y hy e
  have a : Process.agrees (D.step j) x y = true := by
    rw [step,ask,split,agree_append,reads _ _ _ hx hy,reads _ _ _ hx hy]
    exact ⟨p,q⟩
  exact List.all_eq_true.mp a t u

theorem add {is js : List Nat} {i : Nat} (clock : D.times = is++i::js)
    (x : X) (hx : x ∈ D.xs) :
    odds (D.pre is ++ D.step i) D.xs D.pos x =
      odds (D.pre is) D.xs D.pos x * D.charge x i := by
  have a := count_pool (D.pre is ++ D.ask i) D.xs x (D.key i)
    (fun _ hy => D.inlet clock hx hy)
  have b := count_pool ((D.pre is ++ D.ask i) ++ D.split i) D.xs x
    (pair (D.key i) (D.cell i)) (fun y hy => by
      rw [agree_append,D.inlet clock hx hy,split,reads _ _ _ hx hy]; simp [pair])
  rw [step,← List.append_assoc,split,branch_odds _ _ _ _ hx,
    ask,branch_odds _ _ _ _ hx]
  unfold ask at a b
  unfold split at b
  simp only [if_true,Bool.false_eq_true,if_false,Rat.mul_one,a,b]
  rfl

theorem accumulate (is js ks : List Nat) (clock : D.times = is++js++ks)
    (x : X) (hx : x ∈ D.xs) :
    odds (D.pre is ++ D.run js) D.xs D.pos x =
      odds (D.pre is) D.xs D.pos x * prod js (D.charge x) := by
  induction js generalizing is with
  | nil => simp [run,prod]
  | cons i js ih =>
    have next : D.times = (is++[i])++js++ks := by simp [clock]
    have e := ih (is++[i]) next
    have t : D.pre (is++[i]) = D.pre is ++ D.step i := by
      rw [D.pre_append]; simp [run]
    have u : D.run (i::js) = D.step i ++ D.run js := List.flatMap_cons
    rw [u,← List.append_assoc,← t,e,t,D.add (js:=js++ks) (by simp [clock]) x hx,
      Rat.mul_assoc,prod]

theorem full (x : X) (hx : x ∈ D.xs) :
    odds (D.pre D.times) D.xs D.pos x = prod D.times (D.charge x) := by
  have e := D.accumulate [] D.times [] (by simp) x hx
  have h : D.pre [] = tests D.xs false D.gate := by simp [pre,run]
  rw [h,odds_uniform (tests D.xs false D.gate) false _ _ _ _ hx] at e
  · simpa [pre] using e
  · intro t ht
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
    rfl

end Script
end EH26.Laws
