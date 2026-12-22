module

public import EH26.ValuedBits

/-! Translate de Bruijn blocks to fresh word variables. The outer
dummy binder initially assigns every free track the same position. -/

@[expose] public section
namespace EH26.Valued.Indexed
open EH25.SweepCodes
variable {C A B : Type} {n m : Nat} {σ : Nat → Nat} {ρ : Nat → Fin n}

def blocks (m : Nat) : Nat → Word C → Word C
  | 0, p => p
  | k+1, p => blocks m k (.bind (m+k+1) p)

theorem agreeStep (h : Agrees m ρ σ) (i : Fin n) :
    Agrees (m+1) (cons i ρ) (put σ (m+1) i.val) := by
  intro j
  cases j with
  | zero => simp [put,cons]
  | succ j =>
    rw [show m+1-(j+1) = m-j by omega,put,if_neg (by omega)]
    exact h j

theorem stack_step (k : Nat) (x y : Nat → Fin n) :
    stack (k+1) (cons (x 0) y) ρ = cons (x 0) (stack k y ρ) := by
  funext i
  cases i with
  | zero => simp [stack,cons]
  | succ i => simp [stack,cons]

theorem blocks_iff (c : Nat → C) (h : Agrees m ρ σ) (k : Nat) (p : Word C)
    (Q : (Nat → Fin n) → Prop)
    (e : ∀ a b, Agrees (m+k) a b → (p.holds n c b ↔ Q a)) :
    (blocks m k p).holds n c σ ↔ ∃ x, Q (stack k x ρ) := by
  induction k generalizing p Q with
  | zero =>
    rw [blocks,e ρ σ h]
    simp [show ∀ x, stack 0 x ρ = ρ by intro x;funext i;simp [stack]]
    exact ⟨fun q => ⟨ρ,q⟩,fun ⟨_,q⟩ => q⟩
  | succ k ih =>
    rw [blocks]
    have b : ∀ a b, Agrees (m+k) a b →
        ((Sweep.Formula.bind (m+k+1) p).holds n c b ↔ ∃ i : Fin n, Q (cons i a)) := by
      intro a b hb
      constructor
      · rintro ⟨i,hi,r⟩
        exact ⟨⟨i,hi⟩,(e _ _ (agreeStep hb ⟨i,hi⟩)).mp r⟩
      · rintro ⟨i,t⟩
        exact ⟨i.val,i.isLt,(e _ _ (agreeStep hb i)).mpr t⟩
    rw [ih _ _ b]
    constructor
    · rintro ⟨x,i,r⟩
      exact ⟨cons i x,by rw [stack_step (x:=fun _ => i)];exact r⟩
    · rintro ⟨x,r⟩
      have z : cons (x 0) (fun i => x (i+1)) = x := by funext i;cases i <;> rfl
      have t := stack_step (ρ:=ρ) k x (fun i => x (i+1))
      rw [z] at t
      exact ⟨_,x 0,by rwa [← t]⟩

structure Lookup (A B : Type) where
  guard : B → List Bool → Bool
  table : Key A → Code → List Bool → Table

variable [DecidableEq C] (cs : List C) (t : Lookup A B) (c : Nat → C)

def guards (n : Nat) (b : B) (xs : List (Fin n)) :=
  t.guard b (bits cs (fun i : Fin n => c i.val) xs) = true

end EH26.Valued.Indexed
