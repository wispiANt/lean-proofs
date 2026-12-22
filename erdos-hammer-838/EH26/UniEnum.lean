module

public import EH26.UniAtRoot

/-! Exhaustive rational endpoint search for a finite list of polynomials. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R

structure Stages (α : Type) where
  atStage : Nat → List α
  cover : ∀ a, ∃ N, ∀ n ≥ N, a ∈ atStage n

namespace Stages
variable {α β γ : Type}

def pair (s : Stages α) (t : Stages β) : Stages (α × β) where
  atStage n := (s.atStage n).flatMap fun a => (t.atStage n).map fun b => (a,b)
  cover := by
    rintro ⟨a,b⟩
    obtain ⟨N,h⟩ := s.cover a
    obtain ⟨M,k⟩ := t.cover b
    exact ⟨N+M,fun n hn => List.mem_flatMap.mpr
      ⟨a,h n (by omega),List.mem_map.mpr ⟨b,k n (by omega),rfl⟩⟩⟩

def image (s : Stages α) (f : α → β) (onto : ∀ b, ∃ a, f a = b) : Stages β where
  atStage n := (s.atStage n).map f
  cover b := by
    obtain ⟨a,rfl⟩ := onto b
    obtain ⟨N,h⟩ := s.cover a
    exact ⟨N,fun n hn => List.mem_map.mpr ⟨_,h n hn,rfl⟩⟩

def nat : Stages Nat where
  atStage n := List.range (n+1)
  cover a := ⟨a,fun _ h => List.mem_range.mpr (by omega)⟩

def int : Stages Int where
  atStage n := (List.range (n+1)).map Int.ofNat ++ (List.range n).map Int.negSucc
  cover a := by
    cases a with
    | ofNat k => exact ⟨k,fun n hn => List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩))⟩
    | negSucc k => exact ⟨k+1,fun n hn => List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩))⟩

def rational : Stages Rat :=
  (int.pair nat).image (fun z => Rat.divInt z.1 z.2) (fun q => ⟨(q.num,q.den),q.num_divInt_den⟩)

end Stages

end EH26.Sweep.Scalar.Field.Uni.R
