module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two Sidorenko systems over the field of order three

N. Kamčev, A. Liebenau and N. Morrison, *Towards a characterisation of Sidorenko systems*,
arXiv:2107.14413v3, Section 5, pp. 16–17 (Questions 5.4 and 5.5 respectively).

> **Question 5.4.** Does there exist a Sidorenko system whose matrix is not equivalent to a
> matrix where every row is a Sidorenko equation?

> **Question 5.5.** Does there exist a Sidorenko system `L` admitting a graph template which is
> a `C₄`, where `L` is not equivalent to any system admitting a graph template that is a tree?

Both are answered affirmatively over `𝔽₃` by explicit systems: a `(4 × 8)`-system whose graph
template is a 4-cycle (`question55`) and a connected `(13 × 36)`-system (`question54`).

The paper's definitions. An `(m × k)`-system is a full-rank `m × k` matrix `L` over `𝔽_q`
(`m ≤ k`). It is irredundant if it induces no equation `xᵢ = xⱼ` with `i ≠ j`. For `A ⊆ 𝔽_qⁿ`,
`sol_L(A)` is the set of `x ∈ Aᵏ` with `L xᵀ = 0`. **Definition 1.6**: an irredundant
`(m × k)`-system is Sidorenko if `|sol_L(A)| ≥ |A|ᵏ / q^{nm}` for all `n` and all `A ⊆ 𝔽_qⁿ`.
The system admits a graph template if its variables split into disjoint tuples `x⁽¹⁾, …, x⁽ʳ⁾`
such that every form is `L'ᵢ(x⁽ᵘ⁾) - L'ᵢ(x⁽ᵛ⁾)` with `u ≠ v`; the template graph has an edge `uv`
for each form (parallel edges allowed).

The formal reading. A system is given by its solution predicate `P` on `I → 𝔽₃`; a
presentation of it is any family of linear forms with exactly that common kernel, after a
bijective relabelling of the variables. "Not equivalent to a matrix with property X" is stated
as: no presentation has property X. Thus every exclusion below covers all row bases, redundant
generating families and variable orders. A tuple of `A`-elements solves the system when every
coordinate of it solves the scalar system.
-/

noncomputable section
namespace KLM
open Finset
open scoped Classical

/-- The field `𝔽₃`. -/
abbrev F := ZMod 3
/-- The space `𝔽₃ⁿ`. -/
abbrev Space (n : ℕ) := Fin n → F

variable {I J : Type} {n : ℕ}

/-- `sol_L(A)`: the assignments of elements of `A ⊆ 𝔽₃ⁿ` to the variables (repetitions
allowed) such that each of the `n` coordinates is a solution of `P`. -/
def Solutions [Fintype I] (P : (I → F) → Prop) (A : Finset (Space n)) : Finset (I → ↥A) :=
  univ.filter fun x => ∀ j, P (fun i => (x i).val j)

/-- Definition 1.6 for a system of rank `m` in the variables `I`, in integer form:
`|sol(A)| · 3^{nm} ≥ |A|^{|I|}` for every `n` (including `n = 0`) and every `A ⊆ 𝔽₃ⁿ`. -/
def Sidorenko [Fintype I] (P : (I → F) → Prop) (m : ℕ) : Prop :=
  ∀ n (A : Finset (Space n)),
    #(Solutions P A) * Fintype.card (Space n) ^ m ≥ #A ^ Fintype.card I

/-- Irredundant: for distinct variables `i ≠ j` some solution has `xᵢ ≠ xⱼ`, that is, the
system induces no equation `xᵢ = xⱼ`. -/
def Irredundant (P : (I → F) → Prop) : Prop :=
  ∀ i j, i ≠ j → ∃ x, P x ∧ x i ≠ x j

/-- The family of linear forms `L` in the variables `J` presents the system `P` on `I` after
relabelling by `e`: the solutions of `P` are exactly the common zeros of the forms. Rows may be
redundant, and variables can be relabelled by any bijection. -/
def Presents (P : (I → F) → Prop) (e : J ≃ I) {R : Type}
    (L : R → (J → F) →ₗ[F] F) : Prop :=
  ∀ x, P x ↔ ∀ r, L r (x ∘ e) = 0

end KLM

namespace KLM.Cycle
open Finset
open scoped Classical

/-- Eight variables, four tuples `(x₀,x₁), (x₂,x₃), (x₄,x₅), (x₆,x₇)` of a 4-cycle template. -/
abbrev I := Fin 8
/-- The four rows. -/
abbrev V := Fin 4

/-- The two forms on consecutive pairs alternate around 0,1,2,3,0. -/
def matrix (x : I → F) : V → F :=
  ![x 0 + x 1 - (x 2 + x 3), x 2 - x 3 - (x 4 - x 5),
    x 4 + x 5 - (x 6 + x 7), x 6 - x 7 - (x 0 - x 1)]

/-- The `(4 × 8)` coefficient matrix as a linear map `𝔽₃⁸ → 𝔽₃⁴`. -/
def system : (I → F) →ₗ[F] (V → F) where
  toFun := matrix
  map_add' x y := by ext i; fin_cases i <;> simp [matrix] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [matrix] <;> ring

/-- The system of Question 5.5: `x₀+x₁ = x₂+x₃`, `x₂-x₃ = x₄-x₅`, `x₄+x₅ = x₆+x₇`,
`x₆-x₇ = x₀-x₁`. -/
def P (x : I → F) := system x = 0

end KLM.Cycle

namespace KLM
open Finset
open scoped Classical

/-- A graph template: vertices `V` each carry an ordered tuple of variables (slots `S`), the tuples
are pairwise disjoint, and each edge `E` joins `src` to `dst` with a linear form on tuples. The
indexing of vertices, slots and edges is arbitrary. Parallel edges need not use the same form. -/
structure Template (I V S E : Type) where
  pos : V → S → I
  disjoint : Function.Injective (fun p : V × S => pos p.1 p.2)
  src : E → V
  dst : E → V
  form : E → (S → F) →ₗ[F] F

namespace Template
variable {I V S E : Type} (T : Template I V S E)

/-- The row of edge `e`: `L'ₑ(x⁽ˢʳᶜ⁾) - L'ₑ(x⁽ᵈˢᵗ⁾)`. -/
def row (e : E) : (I → F) →ₗ[F] F where
  toFun x := T.form e (x ∘ T.pos (T.src e)) - T.form e (x ∘ T.pos (T.dst e))
  map_add' x y := by
    simp only [Pi.add_comp, map_add]; ring
  map_smul' a x := by
    simp only [Pi.smul_comp, map_smul, smul_sub, RingHom.id_apply]

end Template

namespace Cycle

/-- The coordinate form `(y₀, y₁) ↦ yᵢ`. -/
def coord (i : Fin 2) : (Fin 2 → F) →ₗ[F] F := LinearMap.proj i

/-- The 4-cycle template of the system: tuple `k` is `(x_{2k}, x_{2k+1})`, edge `k` joins `k`
to `k+1 mod 4`, with the form `y₀ + y₁` on edges 0 and 2 and `y₀ - y₁` on edges 1 and 3. -/
def alternating : Template I V (Fin 2) V where
  pos := ![![0,1], ![2,3], ![4,5], ![6,7]]
  disjoint := by
    unfold Function.Injective
    decide
  src := id
  dst := ![1,2,3,0]
  form e :=
    if e = 0 ∨ e = 2 then coord 0 + coord 1
    else coord 0 - coord 1

end Cycle
end KLM

namespace KLM

/-- The template graph is a forest (parallel edges allowed): every nonempty set of edges has a
vertex `u` it meets whose edges in the set all go to one other vertex `v`. -/
def Template.Forest {J U S E : Type} (T : Template J U S E) : Prop :=
  ∀ A : Set E, A.Nonempty → ∃ u v, u ≠ v ∧ (∃ r ∈ A, T.src r = u ∨ T.dst r = u) ∧
    ∀ r ∈ A, (T.src r = u → T.dst r = v) ∧ (T.dst r = u → T.src r = v)

/-- Each row of a block diagonal presentation depends on only one side
of the partition. A Boolean partition suffices to detect any splitting. -/
def Blocks {J E : Type} (M : E → (J → F) →ₗ[F] F) (side : J → Bool) : Prop :=
  ∀ r, ∃ b, ∀ x y, (∀ i, side i = b → x i = y i) → M r x = M r y

end KLM

noncomputable section
namespace KLM.Connected
open Finset

/-- Three groups. -/
abbrev B := Fin 3
/-- Five pairs per group. -/
abbrev C := Fin 5
/-- Group `i` has two variables `(i, none, b)` and five difference pairs
`(i, some j, true/false)`; `3 · 12 = 36` variables. -/
abbrev I := B × Option C × Bool
/-- Rows: one global equation and `3 · 4` difference equations; 13 rows. -/
abbrev Row := Option (B × Fin 4)

variable {G : Type} [AddCommGroup G]

/-- The difference of pair `j` in group `i`. -/
def diff (x : I → G) (i : B) (j : C) := x (i,some j,true) - x (i,some j,false)
/-- The sum of the two remaining variables of group `i` and its common difference. -/
def total (x : I → G) (i : B) := x (i,none,true) + x (i,none,false) + diff x i 0
/-- Row `none`: the sum of the three totals. Row `(i, j)`: pair `j+1` of group `i` has the
difference of pair `0`. -/
def matrix (x : I → F) : Row → F
  | none => ∑ i, total x i
  | some (i,j) => diff x i j.succ - diff x i 0

/-- The `(13 × 36)` coefficient matrix as a linear map. -/
def system : (I → F) →ₗ[F] (Row → F) where
  toFun := matrix
  map_add' x y := by
    funext r
    rcases r with _ | ⟨i,j⟩
    · simp only [matrix,Pi.add_apply]
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      simp only [total,diff,Pi.add_apply]; ring
    · simp only [matrix,diff,Pi.add_apply]; ring
  map_smul' c x := by
    funext r
    rcases r with _ | ⟨i,j⟩
    · simp only [matrix,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl; intro i _
      simp only [total,diff,Pi.smul_apply,smul_eq_mul]; ring
    · simp only [matrix,diff,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

/-- The system of Question 5.4. -/
def P (x : I → F) := system x = 0

end KLM.Connected

namespace KLM

/-- **Question 5.5**, affirmatively. The `(4 × 8)`-system `Cycle.P` has full rank, is
irredundant and Sidorenko, and admits the 4-cycle template `Cycle.alternating`. No presentation
admits a forest template with a common positive tuple length. This excludes all trees. -/
theorem question55 :
    Function.Surjective Cycle.system ∧ Irredundant Cycle.P ∧ Sidorenko Cycle.P 4 ∧
    Presents Cycle.P (Equiv.refl Cycle.I) Cycle.alternating.row ∧
    ∀ {J U S E : Type} [Fintype U] [Fintype S] [Nonempty S]
      (e : J ≃ Cycle.I) (T : Template J U S E), Presents Cycle.P e T.row → ¬ T.Forest := by
  sorry

/-- **Question 5.4**, affirmatively. The `(13 × 36)`-system `Connected.P` has full rank, is
irredundant and Sidorenko, but in every presentation some row is not a Sidorenko equation, and
no presentation is block diagonal (every Boolean splitting of the variables respected by all
rows is trivial). -/
theorem question54 :
    Fintype.card Connected.Row = 13 ∧ Fintype.card Connected.I = 36 ∧
    Function.Surjective Connected.system ∧ Irredundant Connected.P ∧ Sidorenko Connected.P 13 ∧
    ∀ {J E : Type} [Fintype J] (e : J ≃ Connected.I) (M : E → (J → F) →ₗ[F] F),
      Presents Connected.P e M →
      (¬ ∀ r, Sidorenko (fun x => M r x = 0) 1) ∧
      ∀ side, Blocks M side → ∀ i j, side i = side j := by
  sorry

end KLM
