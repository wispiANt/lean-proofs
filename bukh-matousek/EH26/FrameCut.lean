module

public import EH26.FrameLift
public import EH26.FrameDiagonal

@[expose] public section

/-! Realizing finite strict cuts in a nonzero divisible ordered group.
A single sequence of finite lists exhausts all threshold coordinates. -/
namespace EH26.Frame.Linear
open Lean.Grind Std
variable {G M : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]

def Nonzero (G : Type) [IntModule G] [LT G] : Prop := ∃ a : G, 0 < a

theorem midpoint (d : Divisible G) {x y : G} (xy : x < y) : ∃ z, x < z ∧ z < y := by
  obtain ⟨z,h⟩ := d 1 (x+y)
  rw [NatModule.add_nsmul,NatModule.one_nsmul] at h
  exact ⟨z,by grind⟩

theorem finite_cut (d : Divisible G) (nz : Nonzero G)
    (a : Threshold → G) (lo hi : Threshold → Prop) (ps : List Threshold)
    (good : ∀ p ∈ ps, ∀ q ∈ ps, lo p → hi q → a p < a q) :
    ∃ x, (∀ p ∈ ps, lo p → a p < x) ∧ ∀ q ∈ ps, hi q → x < a q := by
  obtain ⟨e,he⟩ := nz
  by_cases l : ∃ p ∈ ps, lo p
  · obtain ⟨p,hp,lp,maxp⟩ := largest a lo ps l
    by_cases u : ∃ q ∈ ps, hi q
    · obtain ⟨q,hq,hq',minq⟩ := largest (fun i => -a i) hi ps u
      obtain ⟨x,left,right⟩ := midpoint d (good p hp q hq lp hq')
      refine ⟨x,fun i h t => Preorder.lt_of_le_of_lt (maxp i h t) left,?_⟩
      intro i h t
      have := minq i h t
      grind
    exact ⟨a p + e,fun i h t => by have := maxp i h t; grind,
      fun i h t => False.elim (u ⟨i,h,t⟩)⟩
  by_cases u : ∃ q ∈ ps, hi q
  · obtain ⟨q,_,_,minq⟩ := largest (fun i => -a i) hi ps u
    exact ⟨a q - e,fun i h t => False.elim (l ⟨i,h,t⟩),
      fun i h t => by have := minq i h t; grind⟩
  exact ⟨0,fun i h t => False.elim (l ⟨i,h,t⟩),fun i h t => False.elim (u ⟨i,h,t⟩)⟩

def alphabet (n : Nat) : List Int :=
  (List.range n).flatMap fun (k : Nat) => [(k : Int),-((k+1 : Nat) : Int)]

def rows (n : Nat) : Nat → List Row
  | 0 => [[]]
  | k+1 => [] :: (alphabet n).flatMap fun i => (rows n k).map (List.cons i)

def stage (n : Nat) : List Threshold :=
  (List.range n).flatMap fun k => (rows n n).map (Prod.mk k)

theorem covers_row (p : Row) : ∃ m, ∀ n, m ≤ n → ∀ k, p.length ≤ k → p ∈ rows n k := by
  induction p with
  | nil =>
    exact ⟨0,fun n _ k _ => by cases k <;> simp [rows]⟩
  | cons i p ih =>
    obtain ⟨m,h⟩ := ih
    have ⟨b,hb⟩ : ∃ b : Nat, ∀ n, b ≤ n → i ∈ alphabet n := by
      cases i with
      | ofNat i =>
        exact ⟨i+1,fun n en => List.mem_flatMap.mpr ⟨i,List.mem_range.mpr en,.head _⟩⟩
      | negSucc i =>
        exact ⟨i+1,fun n en => List.mem_flatMap.mpr
          ⟨i,List.mem_range.mpr en,.tail _ (.head _)⟩⟩
    refine ⟨b+m,fun n en k len => ?_⟩
    cases k with
    | zero => simp at len
    | succ k =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hb _ (by omega),
        List.mem_map.mpr ⟨p,h _ (by omega) k (by simpa using len),rfl⟩⟩)

theorem exhaust (p : Threshold) : ∃ m, ∀ n, m ≤ n → p ∈ stage n := by
  obtain ⟨a,q⟩ := p
  obtain ⟨m,h⟩ := covers_row q
  exact ⟨a+1+m+q.length,fun n hn => List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨q,h n (by omega) n (by omega),rfl⟩⟩⟩

end EH26.Frame.Linear
