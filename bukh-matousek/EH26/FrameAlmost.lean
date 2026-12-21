module

public import EH26.FrameCut
public import EH26.TrajectoryUltra

@[expose] public section

/-! Countably many finite tests hold simultaneously to a depth which
is unbounded modulo a fine ultrafilter on lists of naturals. -/
namespace EH26.Frame.Linear
open Trajectory
open scoped Classical

variable {I A : Type} (U : Ultra I)

theorem all_large (xs : List A) (p : A → I → Prop) (h : ∀ x ∈ xs, U.large (p x)) :
    U.large (fun i => ∀ x ∈ xs, p x i) := by
  induction xs with
  | nil => exact U.all (by simp)
  | cons x xs ih =>
    have first := h x (by simp)
    have rest := ih fun y hy => h _ (List.mem_cons_of_mem x hy)
    exact U.mono (U.both first rest) (fun _ he => List.forall_mem_cons.mpr he)

def Tall (cap : I → Nat) := ∀ n : Nat, U.large (fun i => n ≤ cap i)

theorem exists_tall : ∃ (u : Ultra (List Nat)) (cap : List Nat → Nat), Tall u cap := by
  obtain ⟨u,h⟩ := Ultra.fine Nat
  refine ⟨u,fun xs => xs.foldr max 0,fun n => u.mono (h n) ?_⟩
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons,List.foldr_cons]
    rintro (e | m)
    · omega
    · have t : n ≤ xs.foldr max 0 := ih m
      omega

theorem best (p : Nat → Prop) (h : p 0) (n : Nat) :
    ∃ k, p k ∧ ∀ j, j ≤ n → p j → j ≤ k := by
  induction n with
  | zero => exact ⟨0,h,fun _ le _ => le⟩
  | succ n ih =>
    by_cases ok : p (n+1)
    · exact ⟨n+1,ok,fun _ le _ => le⟩
    obtain ⟨k,hk,top⟩ := ih
    refine ⟨k,hk,fun j le hj => top j ?_ hj⟩
    have ne : j ≠ n+1 := fun e => ok (e ▸ hj)
    omega

theorem diagonalize (cap : I → Nat) (tall : Tall U cap)
    (p : Nat → I → Prop) (zero : ∀ i, p 0 i) (all : ∀ n, U.large (p n)) :
    ∃ k : I → Nat, (∀ i, p (k i) i) ∧ Tall U k := by
  obtain ⟨k,h⟩ := Classical.axiomOfChoice (fun i => best (fun n => p n i) (zero i) (cap i))
  exact ⟨k,fun i => (h i).1,fun n => U.mono (U.both (tall n) (all n))
    (fun i hi => (h i).2 n hi.1 hi.2)⟩

open Lean.Grind Std
variable {G M : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]

theorem realize (cap : I → Nat) (tall : Tall U cap)
    (d : Divisible G) (nz : Nonzero G) (a : Threshold → I → G)
    (lo hi : Threshold → Prop)
    (ok : ∀ p q, lo p → hi q → U.large (fun i => a p i < a q i)) :
    ∃ x : I → G, (∀ p, lo p → U.large (fun i => a p i < x i)) ∧
      ∀ q, hi q → U.large (fun i => x i < a q i) := by
  let valid := fun n i => ∀ p ∈ stage n, ∀ q ∈ stage n, lo p → hi q → a p i < a q i
  have all (n) : U.large (valid n) := by
    apply all_large U (stage n) (fun p i => ∀ q ∈ stage n, lo p → hi q → a p i < a q i)
    intro p _
    apply all_large U (stage n) (fun q i => lo p → hi q → a p i < a q i)
    intro q _
    by_cases h : lo p ∧ hi q
    · exact U.mono (ok _ _ h.1 h.2) (fun _ e _ _ => e)
    exact U.all fun _ l r => False.elim (h ⟨l,r⟩)
  obtain ⟨k,g,high⟩ := diagonalize U cap tall valid (by simp [valid,stage]) all
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice
    (fun i => finite_cut d nz (fun p => a p i) lo hi (stage (k i)) (g i))
  have present (p) : U.large (fun i => p ∈ stage (k i)) := by
    obtain ⟨m,hm⟩ := exhaust p
    exact U.mono (high m) (fun i large => hm _ large)
  exact ⟨x,fun p hp => U.mono (present p) fun i e => (hx i).1 p e hp,
    fun p hp => U.mono (present p) fun i e => (hx i).2 p e hp⟩

end EH26.Frame.Linear
