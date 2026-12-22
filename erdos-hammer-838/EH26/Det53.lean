module

public import EH26.Word53Base

/-! The quantifier order of the deterministic test.
One tuple is shared across every position. The common predicate has
no position input, so even absent colors can constrain its matrices. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Det53
open Std Lean.Grind Natural Trajectory Cert50 Valued
open Valued.Indexed hiding Index Source
open Word53
variable {F C I : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

def bindF : Nat → Word53.Source C → Word53.Source C
  | 0, p => p
  | n+1, p => .scalar .field (bindF n p)

abbrev W (I F : Type) [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] := World Unit I F (Group F)

def supply (w : W I F) : List F → W I F
  | [] => w
  | x::xs => supply (pushWorld w .field x) xs

theorem bind_iff (n : Nat) (p : Word53.Source C) (w : W I F)
    (g : (List C → Prop) → List I → Prop) (ρ : Nat → I) :
    (bindF n p).holds (Natural.value F) w g ρ ↔
      ∃ xs : List F, xs.length = n ∧ p.holds (Natural.value F) (supply w xs) g ρ := by
  induction n generalizing w with
  | zero => simp [bindF,supply]
  | succ n ih =>
    rw [bindF,Indexed.Source.holds]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨xs,len,k⟩ := (ih _).mp h
      exact ⟨x::xs,congrArg (·+1) len,k⟩
    · rintro ⟨_|⟨x,xs⟩,len,k⟩
      · contradiction
      exact ⟨x,(ih _).mpr ⟨xs,Nat.succ.inj len,k⟩⟩

structure Plan (C : Type) where
  shared : Nat
  common : Formula
  sites : List (C × Nat × Formula)

def clauses : List (C × Nat × Formula) → Word53.Source C
  | [] => .literal true
  | (b,n,f)::rest =>
    .both (.neg (.both (.guard (fun cs => cs = [b]) [0])
      (.neg (bindF n (.atom () [0] f))))) (clauses rest)

def Plan.source (p : Plan C) : Word53.Source C :=
  bindF p.shared (.both (.atom () [] p.common) (.neg (.block 1 (.neg (clauses p.sites)))))

def site (w : W I F) (i : I) (n : Nat) (f : Formula) :=
  ∃ z : List F, z.length = n ∧ eval (Natural.value F) (supply w z (.base ()) [i]) f

theorem clauses_iff (ls : List (C × Nat × Formula)) (w : W I F) (c : I → C) (ρ : Nat → I) :
    (clauses ls).holds (Natural.value F) w (fun g is => g (is.map c)) ρ ↔
      ∀ n f, (c (ρ 0),n,f) ∈ ls → site w (ρ 0) n f := by
  induction ls with
  | nil => simp [clauses,Indexed.Source.holds]
  | cons a ls ih =>
    obtain ⟨b,n,f⟩ := a
    simp only [clauses,Indexed.Source.holds,List.map_cons,List.map_nil,List.cons.injEq,
      bind_iff,ih,List.mem_cons,Prod.mk.injEq,and_true,_root_.not_and,Classical.not_not]
    constructor
    · rintro ⟨head,tail⟩ n' f' (⟨e,rfl,rfl⟩|h)
      · exact head e
      · exact tail _ _ h
    · exact fun h => ⟨fun e => h n f (.inl ⟨e,rfl,rfl⟩),fun m q k => h m q (.inr k)⟩

def Realized (p : Plan C) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
    (xs : List Index) :=
  ∃ y : List F, y.length = p.shared ∧
    let w := supply (world (data xs v a)) y
    eval (Natural.value F) (w (.base ()) []) p.common ∧
      ∀ i : Fin xs.length, ∀ n f, (c (xs.get i),n,f) ∈ p.sites → site w i n f

theorem source_iff (p : Plan C) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
    (xs : List Index) :
    Word53.holds p.source c v a xs ↔ (xs ≠ [] → Realized p c v a xs) := by
  simp only [Word53.holds,Plan.source,bind_iff,Indexed.Source.holds,_root_.not_exists,Classical.not_not,
    clauses_iff,Indexed.stack,show 0 < 1 by decide,if_true,Realized]
  constructor
  · intro h ne
    obtain ⟨y,len,k,r⟩ := h ⟨0,List.length_pos_iff.mpr ne⟩
    exact ⟨y,len,k,fun i => r (fun _ => i)⟩
  · intro h i
    obtain ⟨y,len,k,r⟩ := h (List.length_pos_iff.mp (Nat.zero_lt_of_lt i.isLt))
    exact ⟨y,len,k,fun ρ => r (ρ 0)⟩

end EH26.Frame.Det53
