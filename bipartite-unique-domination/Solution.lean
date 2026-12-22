module

public import Perfect
public import KochNarayan

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs are in the library:
`Perfect.Stars.of_perfect`, `orientation`, `upper`, `attain`, `fixed_upper`, `fixed_attain`,
`counterexample`, `family` and `quadratic` in `Perfect.lean`; `KN.maximum`, `KN.perfect_maximum`,
`KN.perfect_iff` and `KN.sharing_gain` in `KochNarayan.lean`; `KN.Net.classification` in
`KochNarayan/Classification.lean`.
-/

namespace Perfect
open Finset
open scoped Classical
noncomputable section

variable {a b : ℕ} {V : Type} [Fintype V]

namespace Stars
variable (s : Stars a b V) (G : V → V → Prop)

variable {s G}

theorem encoding (G : V → V → Prop) (sym : ∀ {x y}, G x y → G y x)
    (col : V → Bool) (bip : ∀ {x y}, G x y → col x ≠ col y)
    (r : C a b → V) (inj : Function.Injective r) (colors : ∀ i, col (r i) = side i)
    (indep : ∀ i j, ¬G (r i) (r j))
    (perfect : ∀ x, x ∉ univ.image r → ∃! i, G (r i) x) :
    ∃ s : Stars a b V, s.root = r ∧ s.PerfectGraph G :=
  of_perfect G sym col bip r inj colors indep perfect

variable (s G)

theorem edge_list (g : s.PerfectGraph G) (x y : V) :
    (G x y ↔ (x,y) ∈ s.edges G ∨ (y,x) ∈ s.edges G) ∧
    ¬ ((x,y) ∈ s.edges G ∧ (y,x) ∈ s.edges G) :=
  orientation s G g x y

theorem prescribed_upper (g : s.PerfectGraph G) (u : s.UniqueMin G) :
    (s.edges G).card ≤ optimum s.p s.q :=
  upper s G g u

theorem prescribed_attain (p : Fin a → ℕ) (q : Fin b → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hq : ∀ j, 2 ≤ q j) :
    ∃ (s : Stars a b (Vertex (Sum.elim p q))) (G : Vertex (Sum.elim p q) →
        Vertex (Sum.elim p q) → Prop),
      s.PerfectGraph G ∧ s.UniqueMin G ∧ (∀ x, ∃ y, G x y) ∧
      (0 < a → 0 < b → Connected G) ∧
      s.p = p ∧ s.q = q ∧ (s.edges G).card = optimum p q :=
  attain p q hp hq

theorem split_upper (s : Stars a b V) (G : V → V → Prop) (g : s.PerfectGraph G)
    (u : s.UniqueMin G) (ni : ∀ x, ∃ y, G x y) :
    (s.edges G).card ≤ split a b s.P s.Q :=
  fixed_upper s G g u ni

theorem split_attain {P Q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 2*a ≤ P) (hq : 2*b ≤ Q) :
    Realized a b P Q (split a b P Q) :=
  fixed_attain ha hb hp hq

theorem case3_exceeded (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    Realized a a (3*a+1+t) (2*a+t) (kochNarayan a t + (a-1)*t) ∧
    kochNarayan a t < kochNarayan a t + (a-1)*t ∧
    a+a+(3*a+1+t)+(2*a+t) = 7*a+1+2*t ∧ 3*(2*a) ≤ 7*a+1+2*t :=
  counterexample a t ha ht

theorem case3_family (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (s : Stars a a V) (G : V → V → Prop),
      Fintype.card V = 7*a+1+2*t ∧
      (∀ x y, G x y → G y x) ∧ (∀ x y, G x y → s.color x ≠ s.color y) ∧
      (∀ x, ∃ y, G x y) ∧ Connected G ∧
      (univ.filter fun x => s.color x = false).card = 3*a+t ∧
      (univ.filter fun x => s.color x = true).card = 4*a+1+t ∧
      s.D.card = 2*a ∧ s.UniqueMin G ∧
      (∀ x ∈ s.D, ∀ y ∈ s.D, ¬G x y) ∧
      (∀ x ∉ s.D, ∃! y, y ∈ s.D ∧ G x y) ∧
      (s.edges G).card = kochNarayan a t + (a-1)*t ∧
      kochNarayan a t < (s.edges G).card :=
  family a t ha ht

theorem case3_quadratic (a : ℕ) (ha : 2 ≤ a) :
    Realized a a (4*a+1) (3*a) (kochNarayan a a + (a-1)*a) ∧
    (9*a+1)^2 ≤ 200*((a-1)*a) :=
  quadratic a ha

theorem case3_seventeen : Realized 2 2 8 5 44 ∧ kochNarayan 2 1 = 43 :=
  ⟨(counterexample 2 1 (by decide) (by decide)).1, rfl⟩

end Stars
end
end Perfect

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V) (c : Bool)

variable {M c}

theorem extremal_classification (hg : 2 ≤ (M.D.card : ℤ))
    (hn : 3*(M.D.card : ℤ) < Fintype.card V) :
    M.edges = total (Fintype.card V) M.D.card ↔
    ∃ c, 1 ≤ M.a c ∧ 1 ≤ M.a (!c) ∧ M.score c = M.B c ∧
      (M.standard c ∨ M.exceptional c) :=
  classification hg hn

end
end KN.Net

namespace KN

open scoped Classical

variable {n g : ℤ}

theorem sharp_maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.edges ≤ allFormula n g) ∧
    Realized n g (allFormula n g) false :=
  maximum hg hn

theorem perfect_sharp_maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.isPerfect → M.edges ≤ perfectFormula n g) ∧
    Realized n g (perfectFormula n g) true :=
  perfect_maximum hg hn

theorem perfect_attains_iff (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∃ (V : Type) (_ : Fintype V) (M : Net V), (Fintype.card V : ℤ) = n ∧
      (M.D.card : ℤ) = g ∧ M.isPerfect ∧ M.edges = allFormula n g) ↔
    n = 3*g ∨ n-3*g ≥ 2*g-6 :=
  perfect_iff hg hn

theorem sharing_gain_at (g : ℤ) (hg : 2 ≤ g) :
    allFormula (4*g-2) g - perfectFormula (4*g-2) g = (g-2)^2/8 :=
  sharing_gain g hg

theorem thirteen_four : allFormula 13 4 = 22 ∧ perfectFormula 13 4 = 21 := by
  decide

end KN
