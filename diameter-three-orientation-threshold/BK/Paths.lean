module

public import BK.Counting

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {a b c d : V n} {S : Finset (V n)}

lemma touchKey : Touch S (key a b) ↔ a ∈ S ∨ b ∈ S := by
  unfold Touch key
  split <;> simp [or_comm]

lemma trial3 (aa : a ∉ S) (bb : b ∉ S) (cc : c ∉ S) (dd : d ∉ S)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (ab : a ≠ b)
    {P : Coin n → Prop}
    (h : ∀ f, toss f a c → (c ≠ d → toss f c d) → toss f d b → P f) :
    ∃ (T : Finset (V n)) (p : Trial n), T.card ≤ 2 ∧ a ∉ T ∧ b ∉ T ∧
      (∀ l, l = p.i ∨ l = p.j ∨ l = p.k → Touch T l ∧ ¬ Touch S l) ∧
      ∀ f, p.ok f → P f := by
  let val : Coin n := fun l => if l = key a c then bit a c
    else if l = key d b then bit d b else bit c d
  have e : key d b ≠ key a c := fun k => by have := sameKey k; grind
  have i : key c d ≠ key a c := fun k => by have := sameKey k; grind
  have j : key c d ≠ key d b := fun k => by have := sameKey k; grind
  refine ⟨{c,d}, ⟨key a c,key c d,key d b,val⟩, ?_, by simp [*], by simp [*], ?_, ?_⟩
  · simpa using cap c ({d} : Finset _)
  · intro l hl
    rcases hl with rfl|rfl|rfl <;> simp [touchKey, *]
  · intro f hf
    simp only [Trial.ok,val,if_pos rfl,if_neg e,if_neg i,if_neg j] at hf
    exact h f hf.1 (fun _ => hf.2.1) hf.2.2

def Anti (R : Reln n) := ∀ a b, R a b → ¬ R b a
def orient (G : Graph n) (R : Reln n) (f : Coin n) : Reln n := fun a b =>
  G.adj a b ∧ (R a b ∨ (¬ R b a ∧ toss f a b))

lemma oriented (G : Graph n) {R : Reln n} (hr : Anti R) (f : Coin n) :
    Orients G (orient G R f) := by
  constructor
  · intro a b
    unfold orient
    constructor
    · intro h
      have ne : a ≠ b := by rintro rfl; exact G.loop _ h
      have := flip f ne
      have := G.sym h
      grind
    · exact fun h => h.elim And.left (fun k => G.sym k.1)
  · intro a b h k
    have ne : a ≠ b := by rintro rfl; exact G.loop _ h.1
    have := flip f ne
    have := hr a b
    unfold orient at *
    grind

/-- Only the reverse prescription can obstruct a trial. -/
lemma extend (hn : RangeOK n t) (G : Graph n) {R : Reln n} (hr : Anti R)
    (Q : Reln n)
    (h : ∀ a b, Q a b → a ≠ b → ∀ S : Finset (V n), S.card + 2 ≤ 2*t →
      ∃ c ∉ S, G.adj a c ∧ G.adj b c ∧ ¬ R c a ∧ ¬ R b c) :
    ∃ D, Orients G D ∧ (∀ a b, G.adj a b → R a b → D a b) ∧
      ∀ a b, Q a b → Two D a b := by
  obtain ⟨f,hf⟩ := simultaneous hn (fun a b f => Q a b → Two (orient G R f) a b) (by
    intro a b
    by_cases k : Q a b ∧ a ≠ b
    · right
      intro S hs aa bb
      obtain ⟨c,cc,ac,bc,i,j⟩ := h a b k.1 k.2 S hs
      have l : a ≠ c := by rintro rfl; exact G.loop _ ac
      have m : b ≠ c := by rintro rfl; exact G.loop _ bc
      apply trial3 aa bb cc cc l l m m k.2
      exact fun f x _ y _ => .inr (.inr ⟨c,⟨ac,.inr ⟨i,x⟩⟩,⟨G.sym bc,.inr ⟨j,y⟩⟩⟩)
    · -- Vacuous demands are handled separately below.
      have : a = b ∨ ¬ Q a b := by grind
      exact .inl (fun f q => .inl (this.resolve_right (not_not.mpr q))))
  exact ⟨_,oriented G hr f,fun _ _ e r => ⟨e,.inl r⟩,hf⟩
