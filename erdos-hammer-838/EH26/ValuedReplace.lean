module

public import EH26.ValuedIndex

/-! Read every atom near the same final segment, without capturing
index variables under nested blocks. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
variable {A B I : Type}

def skip (l n i : Nat) := if i < l then i else i+n

def tags (l n : Nat) := (List.range n).map (l+·)

def replace (d : Depth) (k : Kind) (s : Name A) (l : Nat) : Body A B → Body A B
  | .literal b => .literal b
  | .guard b xs => .guard b (xs.map (skip l s.arity))
  | .atom a xs p => .atom (.pair s.arity s.key a)
      (tags l s.arity ++ xs.map (skip l s.arity)) (together d k s.body p)
  | .neg p => .neg (replace d k s l p)
  | .both p q => .both (replace d k s l p) (replace d k s l q)
  | .block n p => .block n (replace d k s (n+l) p)

structure Fits (l n : Nat) (x ρ σ : Nat → I) : Prop where
  read : ∀ i, σ (skip l n i) = ρ i
  fixed : ∀ i, i < n → σ (l+i) = x i

theorem fits (n : Nat) (x ρ : Nat → I) : Fits 0 n x ρ (stack n x ρ) := by
  constructor
  · intro i
    simp [skip,stack]
    omega
  · intro i h; simp [stack,h]

variable {l n : Nat} {x ρ σ : Nat → I}

theorem Fits.args (h : Fits l n x ρ σ) (xs : List Nat) :
    (xs.map (skip l n)).map σ = xs.map ρ := by
  simp only [List.map_map,Function.comp_def,h.read]

theorem Fits.tags (h : Fits l n x ρ σ) :
    (tags l n).map σ = Indexed.args n x := by
  rw [Indexed.tags,List.map_map]
  exact List.map_congr_left fun i m => h.fixed i (List.mem_range.mp m)

theorem Fits.stack (h : Fits l n x ρ σ) (m : Nat) (z : Nat → I) :
    Fits (m+l) n x (stack m z ρ) (stack m z σ) := by
  constructor
  · intro i
    by_cases t : i < m
    · rw [show skip (m+l) n i = i by unfold skip;split <;> omega]
      simp [Indexed.stack,t]
    have e : skip (m+l) n i = m + skip l n (i-m) := by
      unfold skip; split <;> split <;> omega
    rw [e,Indexed.stack,if_neg (by omega),Nat.add_sub_cancel_left,h.read,
      Indexed.stack,if_neg t]
  intro i hi
  rw [Indexed.stack,if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,h.fixed i hi]

def region (v : Valuation F G) (w : World A I F G) (k : Kind) (s : Name A)
    (x : Nat → I) : Reader A I Formula :=
  fun a xs p => Edge.Near (Name.atIndex v w k s x) (onLine v (w a xs) k p)

variable (v : Valuation F G) {d : Depth} {w : World A I F G}
    (g : B → List I → Prop) (k : Kind)

theorem replace_iff (good : Good d w) (s : Name A) (p : Body A B)
    (h : Fits l s.arity x ρ σ) :
    (replace d k s l p).holds g (reader v w) σ ↔ p.holds g (region v w k s x) ρ := by
  induction p generalizing l ρ σ with
  | literal => rfl
  | guard => simp only [replace,Index.holds,h.args]
  | atom a xs p =>
    rw [replace,Index.holds,List.map_append,h.args,h.tags]
    have e := together_iff v good s.key a (args s.arity x) (xs.map ρ) k s.body p
    rw [show (args s.arity x).length = s.arity by simp [args]] at e
    exact e
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | block n _ ih => exact exists_congr fun z => ih (h.stack n z)

end Indexed
end EH26.Valued
