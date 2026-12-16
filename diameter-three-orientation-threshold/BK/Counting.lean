module

public import BK.Base

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n : ℕ}
abbrev Edge (n : ℕ) := V n × V n
abbrev Coin (n : ℕ) := Edge n → Bool

def key (a b : V n) : Edge n := if a < b then (a,b) else (b,a)
def bit (a b : V n) : Bool := decide (a < b)
def toss (f : Coin n) (a b : V n) := f (key a b) = bit a b

lemma sameKey {a b c d : V n} (h : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold key at h
  split at h <;> split at h <;> simp at h <;> grind

lemma flip (f : Coin n) {a b : V n} (h : a ≠ b) : toss f a b ↔ ¬ toss f b a := by
  have e : key a b = key b a := by unfold key; split <;> split <;> grind
  unfold toss bit
  rw [e]
  cases f (key b a) <;> simp <;> grind

/-- A trial specifies three bits. Repeated indices allow shorter paths. -/
structure Trial (n : ℕ) where
  i : Edge n
  j : Edge n
  k : Edge n
  val : Coin n

def Trial.ok (p : Trial n) (f : Coin n) :=
  f p.i = p.val p.i ∧ f p.j = p.val p.j ∧ f p.k = p.val p.k

def Trial.set (p : Trial n) (f : Coin n) : Coin n := fun l =>
  if l = p.i ∨ l = p.j ∨ l = p.k then p.val l else f l

/-- Overwrite the three bits and retain their old values. This injects A into eight
copies of its successful assignments, even if some of the indices coincide. -/
lemma stepCount (p : Trial n) (A : Finset (Coin n))
    (h : ∀ f ∈ A, p.set f ∈ A) :
    8 * (A.filter fun f => ¬ p.ok f).card ≤ 7 * A.card := by
  let B := A.filter p.ok
  have sub : A.card ≤ (B ×ˢ (univ : Finset (Bool × Bool × Bool))).card := by
    apply card_le_card_of_injOn (fun f => (p.set f, f p.i, f p.j, f p.k))
    · intro f hf
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h f hf, by simp [Trial.ok, Trial.set]⟩,mem_univ _⟩
    · intro f _ g _ e
      simp only [Prod.mk.injEq] at e
      funext l
      have a := congrFun e.1 l
      unfold Trial.set at a
      split at a <;> grind
  rw [card_product] at sub
  have e : (univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [e] at sub
  have := card_filter_add_card_filter_not (s := A) p.ok
  unfold B at sub
  omega

def Touch (S : Finset (V n)) (e : Edge n) := e.1 ∈ S ∨ e.2 ∈ S
def Stable (A : Finset (Coin n)) (S : Finset (V n)) :=
  ∀ f ∈ A, ∀ g, (∀ l, ¬ Touch S l → g l = f l) → g ∈ A

/-- Greedy supply of trials after discarding up to two vertices per previous choice. -/
def Supply (t : ℕ) (a b : V n) (P : Coin n → Prop) :=
  ∀ S : Finset (V n), S.card + 2 ≤ 2*t → a ∉ S → b ∉ S →
    ∃ (T : Finset (V n)) (p : Trial n), T.card ≤ 2 ∧ a ∉ T ∧ b ∉ T ∧
      (∀ l, l = p.i ∨ l = p.j ∨ l = p.k → Touch T l ∧ ¬ Touch S l) ∧
      ∀ f, p.ok f → P f

/-- Cover failures by a set stable under changes on edges meeting S. In the induction
step the later trials avoid T, so setting the current bits preserves their failure set. -/
lemma countBad {t : ℕ} {P : Coin n → Prop} {a b : V n} (h : Supply t a b P)
    (r : ℕ) (S : Finset (V n)) (hs : S.card + 2*r ≤ 2*t) (aa : a ∉ S) (bb : b ∉ S) :
    ∃ A : Finset (Coin n), Stable A S ∧ (∀ f, ¬ P f → f ∈ A) ∧
      8^r * A.card ≤ 7^r * Fintype.card (Coin n) := by
  induction r generalizing S with
  | zero => exact ⟨univ, fun _ _ g _ => mem_univ g, fun f _ => mem_univ f, by simp⟩
  | succ r ih =>
    obtain ⟨T,p,ht,at₁,bt₁,hp,hgood⟩ := h S (by omega) aa bb
    obtain ⟨A,ha,hb,hc⟩ := ih (S ∪ T) (by have := card_union_le S T; omega) (by simp [*]) (by simp [*])
    refine ⟨A.filter fun f => ¬ p.ok f, ?_, ?_, ?_⟩
    · intro f hf g hg
      obtain ⟨hf,hf'⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨ha f hf g (fun l hl => hg l ?_), ?_⟩
      · simp [Touch] at *; grind
      · unfold Trial.ok at hf' ⊢
        rw [hg _ (hp p.i (by simp)).2, hg _ (hp p.j (by simp)).2, hg _ (hp p.k (by simp)).2]
        exact hf'
    · exact fun f hf => mem_filter.mpr ⟨hb f hf,fun k => hf (hgood f k)⟩
    · have st := stepCount p A (by
        intro f hf
        apply ha f hf
        intro l hl
        unfold Trial.set
        split
        · next e =>
            have := (hp l e).1
            simp [Touch] at hl this
            grind
        · rfl)
      rw [pow_succ, pow_succ]
      calc
        _ = 8^r * (8 * (A.filter fun f => ¬ p.ok f).card) := by ring
        _ ≤ 8^r * (7 * A.card) := Nat.mul_le_mul_left _ st
        _ = 7 * (8^r * A.card) := by ring
        _ ≤ 7 * (7^r * Fintype.card (Coin n)) := Nat.mul_le_mul_left _ hc
        _ = _ := by ring

/-- Interface between graph arguments and the numerical estimate in BK.Cutoff. -/
structure RangeOK (n t : ℕ) : Prop where
  large : 5000 ≤ n
  trials : 64*t ≤ n+63
  union : n*n*7^t < 8^t

/-- Union bound on at most n² demands. Different demands can reuse the same bits. -/
lemma simultaneous {t : ℕ} (hn : RangeOK n t) (P : V n → V n → Coin n → Prop)
    (h : ∀ a b, (∀ f, P a b f) ∨ Supply t a b (P a b)) : ∃ f, ∀ a b, P a b f := by
  let A (e : Edge n) := univ.filter fun f => ¬ P e.1 e.2 f
  let N := Fintype.card (Coin n)
  have bound (e : Edge n) : 8^t * (A e).card ≤ 7^t * N := by
    rcases h e.1 e.2 with k|k
    · have e0 : A e = ∅ := by ext; simp [A,k]
      simp [e0]
    obtain ⟨B,_,hb,hc⟩ := countBad k t ∅ (by simp) (by simp) (by simp)
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card fun f hf => hb f (mem_filter.mp hf).2)) hc
  by_contra! bad
  have all : (univ : Finset (Coin n)) ⊆ univ.biUnion A := by
    intro f _
    obtain ⟨a,b,k⟩ := bad f
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,k⟩⟩
  have hle : N ≤ ∑ e, (A e).card := (card_le_card all).trans card_biUnion_le
  have pos : 0 < N := Fintype.card_pos
  apply (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hn.union pos))
  calc
    _ ≤ 8^t * ∑ e, (A e).card := Nat.mul_le_mul_left _ hle
    _ = ∑ e, 8^t * (A e).card := mul_sum ..
    _ ≤ ∑ _e : Edge n, 7^t * N := sum_le_sum (fun e _ => bound e)
    _ = _ := by simp [Edge,V,mul_assoc]
