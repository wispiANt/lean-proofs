module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Endpoint words for the Karp–Sipser rectangle count.
Mark two occurrences of each letter and freely order the remaining positions.
The factorials are never divided in the natural numbers.
-/
namespace KSRect
open Fintype
noncomputable section
variable {α : Type} {q r : ℕ}

def Twice (α : Type) (q : ℕ) :=
  {w : Fin q → α // ∀ a, ∃ i j, i ≠ j ∧ w i = a ∧ w j = a}

instance [Fintype α] : Fintype (Twice α q) := by
  classical
  unfold Twice
  infer_instance

private theorem mark (w : Twice α q) :
    ∃ f : α × Bool → Fin q, Function.Injective f ∧ ∀ x, w.val (f x) = x.1 := by
  choose i j h using w.property
  let f (x : α × Bool) := if x.2 then i x.1 else j x.1
  have spec (x : α × Bool) : w.val (f x) = x.1 := by
    rcases x with ⟨a,b⟩
    cases b
    · exact (h a).2.2
    · exact (h a).2.1
  refine ⟨f, ?_, spec⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have e : a = c := (spec _).symm.trans ((congrArg w.val he).trans (spec _))
  subst c
  cases b <;> cases d
  · rfl
  · exact ((h a).1 he.symm).elim
  · exact ((h a).1 he).elim
  · rfl

variable [Fintype α]

theorem twice_size (w : Twice α q) : 2 * card α ≤ q := by
  obtain ⟨f,hf,_⟩ := mark w
  simpa [card_prod, Nat.mul_comm] using card_le_of_injective f hf

private abbrev Positions (α : Type) (r : ℕ) := (α × Bool) ⊕ Fin r

private theorem extend_mark (eq : q = 2 * card α + r) (w : Twice α q) :
    ∃ e : Positions α r ≃ Fin q, ∀ a b, w.val (e (.inl (a,b))) = a := by
  classical
  obtain ⟨f,hf,spec⟩ := mark w
  let e := Equiv.ofInjective f hf
  have sz : card ↥((Set.range f)ᶜ) = r := by
    rw [card_compl_set, ← card_congr e, card_prod, card_bool, card_fin, eq, Nat.mul_comm (card α)]
    omega
  let z := (equivFinOfCardEq sz).symm
  exact ⟨(Equiv.sumCongr e z).trans (Equiv.Set.sumCompl (Set.range f)),
    fun a b => spec (a,b)⟩

private def swapMarks (s : α → Bool) : α × Bool ≃ α × Bool where
  toFun x := (x.1, Bool.xor x.2 (s x.1))
  invFun x := (x.1, Bool.xor x.2 (s x.1))
  left_inv := by rintro ⟨x,b⟩; simp
  right_inv := by rintro ⟨x,b⟩; simp

private abbrev Input (α : Type) (q r : ℕ) :=
  Twice α q × (α → Bool) × Equiv.Perm (Fin r)

private abbrev Output (α : Type) (q r : ℕ) :=
  (Positions α r ≃ Fin q) × (Fin r → α)

private def reorder (eq : q = 2 * card α + r) (x : Input α q r) :
    Positions α r ≃ Fin q :=
  (Equiv.sumCongr (swapMarks x.2.1) x.2.2).trans (extend_mark eq x.1).choose

private def encode (eq : q = 2 * card α + r) (x : Input α q r) : Output α q r :=
  (reorder eq x, fun i => x.1.val (reorder eq x (.inr i)))

private theorem recover (eq : q = 2 * card α + r) (x : Input α q r) (i : Fin q) :
    x.1.val i = Sum.elim Prod.fst (encode eq x).2 ((encode eq x).1.symm i) := by
  obtain ⟨j,rfl⟩ := (encode eq x).1.surjective i
  rw [Equiv.symm_apply_apply]
  rcases j with ⟨a,b⟩ | i
  · exact (extend_mark eq x.1).choose_spec a (Bool.xor b (x.2.1 a))
  · rfl

private theorem inject (eq : q = 2 * card α + r) : Function.Injective (encode eq) := by
  intro x y h
  have word : x.1 = y.1 := by
    apply Subtype.ext
    funext i
    rw [recover eq x, recover eq y, h]
  rcases x with ⟨u,s,σ⟩
  rcases y with ⟨v,t,τ⟩
  change u = v at word
  subst v
  have e : reorder eq (u,s,σ) = reorder eq (u,t,τ) := congrArg Prod.fst h
  have ff (i : Positions α r) :=
    (extend_mark eq u).choose.injective
      (show (extend_mark eq u).choose (Equiv.sumCongr (swapMarks s) σ i) =
          (extend_mark eq u).choose (Equiv.sumCongr (swapMarks t) τ i) from
        DFunLike.congr_fun e i)
  have st : s = t := by
    funext a
    have z : (a, Bool.xor false (s a)) = (a, Bool.xor false (t a)) :=
      Sum.inl.inj (ff (.inl (a,false)))
    simpa using congrArg Prod.snd z
  have perm : σ = τ := by
    apply Equiv.ext
    intro i
    exact Sum.inr.inj (ff (.inr i))
  rw [st,perm]

theorem twice_bound (eq : q = 2 * card α + r) :
    card (Twice α q) * (2 ^ card α * r.factorial) ≤ q.factorial * card α ^ r := by
  classical
  have e : card (Positions α r) = q := by
    simp [Positions,card_sum,card_prod,eq,Nat.mul_comm]
  have z := card_le_of_injective _ (inject eq)
  unfold Input Output at z
  rw [card_prod,card_prod,card_fun,card_bool,card_perm,card_fin,card_prod,
    card_equiv (equivFinOfCardEq e),e,card_fun,card_fin] at z
  exact z
end
end KSRect
