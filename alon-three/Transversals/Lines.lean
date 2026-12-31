module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

-- LineSmall
section
/-
Scalar functions represented by a univariate polynomial of bounded degree.
-/

namespace MaximumTransversals.Scalar

def Small {F : Type} [Field F] (k : ℕ) (f : F → F) : Prop :=
  ∃ p : Polynomial F, p.natDegree ≤ k ∧ ∀ x, p.eval x = f x

end MaximumTransversals.Scalar
end

-- CosetCount
section
/-
Finite counting estimates for the scalar coset test.
Only the zero parameter on a line is charged at full error.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {Y Z : Type} [Fintype Y] [Fintype Z]

/-- Number of exceptions to a predicate. -/
def miss (p : Y → Prop) : ℕ := (univ.filter fun y => ¬ p y).card

lemma miss_sum (p : Y → Prop) :
    miss p = ∑ y, if ¬ p y then (1 : ℕ) else 0 := by
  exact card_filter _ _

lemma miss_and (p q : Y → Prop) :
    miss (fun y => p y ∧ q y) ≤ miss p + miss q := by
  simp only [miss_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hp : p y <;> by_cases hq : q y <;> simp [hp, hq]

lemma miss_bij (e : Y ≃ Y) (p : Y → Prop) :
    miss (fun y => p (e y)) = miss p := by
  rw [miss_sum, miss_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- An upper bound in units of one sixty-fourth of the space. -/
def Cost (p : Y → Prop) (n : ℕ) : Prop := 64 * miss p ≤ n * Fintype.card Y

namespace Cost
variable {p q : Y → Prop} {n m : ℕ}

lemma and (hp : Cost p n) (hq : Cost q m) :
    Cost (fun y => p y ∧ q y) (n+m) := by
  unfold Cost
  rw [add_mul]
  exact (Nat.mul_le_mul_left _ (miss_and p q)).trans
    (by rw [mul_add]; exact Nat.add_le_add hp hq)

lemma bij (hp : Cost p n) (e : Y ≃ Y) : Cost (fun y => p (e y)) n := by
  unfold Cost
  rw [miss_bij]
  exact hp

lemma fst (hp : Cost p n) (Z : Type) [Fintype Z] :
    Cost (fun y : Y × Z => p y.1) n := by
  have he : miss (fun y : Y × Z => p y.1) = miss p * Fintype.card Z := by
    simp only [miss_sum, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_comm, ← card_univ (α := Z)]
    exact sum_const_nat (fun _ _ => rfl)
  unfold Cost
  rw [he, Fintype.card_prod, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hp

lemma snd (hp : Cost p n) (Z : Type) [Fintype Z] :
    Cost (fun y : Z × Y => p y.2) n := by
  have he : miss (fun y : Z × Y => p y.2) = Fintype.card Z * miss p := by
    rw [miss_sum, miss_sum, Fintype.sum_prod_type, ← card_univ (α := Z)]
    exact sum_const_nat (fun _ _ => rfl)
  unfold Cost
  rw [he, Fintype.card_prod, mul_left_comm 64, mul_left_comm n]
  exact Nat.mul_le_mul_left _ hp

lemma witness [Nonempty Y] (hp : Cost p n) (hn : n < 64) : ∃ y, p y := by
  by_contra hf
  have h : miss p = Fintype.card Y := by
    have hh : ∀ y, ¬p y := fun y hpy => hf ⟨y,hpy⟩
    simp [miss, hh]
  unfold Cost at hp
  rw [h] at hp
  exact Nat.not_lt_of_le hp (Nat.mul_lt_mul_of_pos_right hn Fintype.card_pos)

end Cost

variable {F A : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]

/-- A nonzero time carries the uniform direction to the uniform point. -/
def rayEquiv (a : A) (t : F) (ht : t ≠ 0) : A ≃ A where
  toFun u := a + t • u
  invFun x := t⁻¹ • (x-a)
  left_inv u := by simp [inv_smul_smul₀ ht]
  right_inv x := by simp [smul_inv_smul₀ ht]

/-- From any base point, at least one quarter of directions have ≤1/8 error. -/
lemma many_rays (p : A → Prop) (hp : 16 * miss p ≤ Fintype.card A)
    (a : A) (hQ : 32 ≤ Fintype.card F) :
    Cost (fun u : A => 8 * miss (fun t : F => p (a+t • u)) ≤ Fintype.card F) 48 := by
  let k := fun u : A => miss (fun t : F => p (a+t • u))
  have havg : 16 * ∑ u, k u ≤ Fintype.card F * Fintype.card A + 16 * Fintype.card A := by
    have hsum : ∑ u, k u = ∑ t : F, miss (fun u : A => p (a+t • u)) := by
      simp only [k, miss_sum]
      exact sum_comm
    rw [hsum, mul_sum]
    calc
      _ ≤ ∑ t : F, (Fintype.card A + if t = 0 then 16 * Fintype.card A else 0) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t = 0
        · rw [ite_eq_left ht]
          have h : ∀ q : A → Prop, miss q ≤ Fintype.card A := by
            intro q
            exact (card_filter_le _ _).trans (le_of_eq card_univ)
          exact (Nat.mul_le_mul_left _ (h _)).trans (Nat.le_add_left _ _)
        · rw [ite_eq_right ht, add_zero]
          exact (congrArg (16 * ·) (miss_bij (rayEquiv a t ht) p)).le.trans hp
      _ = _ := by simp [sum_add_distrib]
  let ok := fun u => 8 * k u ≤ Fintype.card F
  have htel : Fintype.card F * miss ok ≤ 8 * ∑ u, k u := by
    rw [miss_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro u _
    by_cases h : ok u
    · simp [h]
    · rw [ite_eq_left h, mul_one]
      exact le_of_not_ge h
  change 64 * miss ok ≤ 48 * Fintype.card A
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F by omega)
  calc
    _ = 64 * (Fintype.card F * miss ok) := by ring
    _ ≤ 64 * (8 * ∑ u, k u) := Nat.mul_le_mul_left _ htel
    _ = 32 * (16 * ∑ u, k u) := by ring
    _ ≤ 32 * (Fintype.card F * Fintype.card A + 16 * Fintype.card A) :=
      Nat.mul_le_mul_left _ havg
    _ ≤ Fintype.card F * (48 * Fintype.card A) := by
      have h := Nat.mul_le_mul_right (Fintype.card A) hQ
      rw [mul_add]
      rw [mul_left_comm (Fintype.card F) 48]
      omega

end MaximumTransversals.Scalar.Coset
end
end

-- CosetPoly
section
/-
Low-degree restrictions of scalar gates and their zero test.
A gate has a constant, three linear terms, an input square and a
predecessor product. The coefficients need not be constant on lines.
-/

open Finset Polynomial
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F : Type} [Field F] {h k m n : ℕ} {a b : F → F}

lemma sm_le (ha : Small m a) (hm : m ≤ n) : Small n a := by
  obtain ⟨p,hp,e⟩ := ha
  exact ⟨p,hp.trans hm,e⟩

lemma sm_add (ha : Small n a) (hb : Small n b) :
    Small n (fun t => a t + b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_add,ep,eq]⟩

lemma sm_sub (ha : Small n a) (hb : Small n b) :
    Small n (fun t => a t - b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_sub,ep,eq]⟩

lemma sm_mul (ha : Small m a) (hb : Small n b) :
    Small (m+n) (fun t => a t * b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul,ep,eq]⟩

lemma sm_const (c : F) (n : ℕ) : Small n (fun _ : F => c) :=
  ⟨C c, by rw [natDegree_C]; exact Nat.zero_le _, fun _ => eval_C⟩

lemma sm_affine (a b : F) : Small 1 (fun t : F => a + t*b) := by
  refine ⟨C a + X*C b, ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  · intro t
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X]

/-- A polynomial of degree ≤ half the field size vanishing at a strict
majority of points vanishes identically. -/
lemma sm_zero [Fintype F] (ha : Small n a) (hn : 2*n ≤ Fintype.card F)
    (p : F → Prop) (hmiss : 2 * miss p < Fintype.card F)
    (he : ∀ t, p t → a t = 0) : a 0 = 0 := by
  obtain ⟨g,hg,eg⟩ := ha
  by_cases hz : g = 0
  · rw [← eg, hz, eval_zero]
  have hsub : univ.filter p ⊆ g.roots.toFinset := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hz).mpr
    exact (eg t).trans (he t (mem_filter.mp ht).2)
  have hc := (card_le_card hsub).trans (g.roots.toFinset_card_le.trans (card_roots' g))
  have hs : (univ.filter p).card + miss p = Fintype.card F :=
    (card_filter_add_card_filter_not p).trans card_univ
  omega

variable {A : Type} [AddCommGroup A] [Module F A]

abbrev Triple (A : Type) := A × A × A

/-- A coefficient field has bounded degree on every parametrized line. -/
def OnLines (k : ℕ) (c : A → F) : Prop :=
  ∀ x v : A, Small k (fun t : F => c (x + t • v))

/-- The gate after replacing each wire by a low-degree univariate. -/
def Restricted (k h : ℕ) (H : A → F → F → F → F) : Prop :=
  ∀ (X V : A) (f g l : F → F), Small h f → Small h g → Small h l →
    Small (k+2*h) (fun t => H (X+t • V) (f t) (g t) (l t))

def gate (c₀ c₁ c₂ c₃ c₄ c₅ : A → F) (X : A) (x y z : F) : F :=
  c₀ X + c₁ X * x + c₂ X * y + c₃ X * z + c₄ X * x * x + c₅ X * y * z

theorem gate_restricted {c₀ c₁ c₂ c₃ c₄ c₅ : A → F} (h : ℕ)
    (h₀ : OnLines k c₀) (h₁ : OnLines k c₁) (h₂ : OnLines k c₂)
    (h₃ : OnLines k c₃) (h₄ : OnLines k c₄) (h₅ : OnLines k c₅) :
    Restricted k h (gate c₀ c₁ c₂ c₃ c₄ c₅) := by
  intro X V f g l hf hg hl
  exact sm_add (sm_add (sm_add (sm_add (sm_add
    (sm_le (h₀ X V) (by omega))
    (sm_le (sm_mul (h₁ X V) hf) (by omega)))
    (sm_le (sm_mul (h₂ X V) hg) (by omega)))
    (sm_le (sm_mul (h₃ X V) hl) (by omega)))
    (sm_le (sm_mul (sm_mul (h₄ X V) hf) hf) (by omega)))
    (sm_le (sm_mul (sm_mul (h₅ X V) hg) hl) (by omega))

end MaximumTransversals.Scalar.Coset
end
end

-- CosetAxes
section
/-
Finite grids in a coordinate space, including products of three spaces.
The same interpolation lemmas work for a wire and for a gate coefficient.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {I J A B F : Type} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {m n : ℕ}

lemma sm_sum {U : Type} (s : Finset U) (p : U → F → F) (hp : ∀ i, Small n (p i)) :
    Small n (fun t => ∑ i ∈ s, p i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (sm_const (0 : F) n)
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact sm_add (hp a) ih

namespace OnLines
variable {a b : A → F}

lemma const (c : F) (n : ℕ) : OnLines n (fun _ : A => c) :=
  fun _ _ => sm_const c n

lemma lin (l : A →ₗ[F] F) : OnLines 1 (fun x => l x) := by
  intro x v
  simp only [map_add, map_smul, smul_eq_mul]
  exact sm_affine _ _

lemma le (ha : OnLines m a) (hm : m ≤ n) : OnLines n a :=
  fun x v => sm_le (ha x v) hm

lemma add (ha : OnLines n a) (hb : OnLines n b) :
    OnLines n (fun x => a x + b x) := fun x v => sm_add (ha x v) (hb x v)

lemma sub (ha : OnLines n a) (hb : OnLines n b) :
    OnLines n (fun x => a x - b x) := fun x v => sm_sub (ha x v) (hb x v)

lemma mul (ha : OnLines m a) (hb : OnLines n b) :
    OnLines (m+n) (fun x => a x * b x) := fun x v => sm_mul (ha x v) (hb x v)

lemma sum {U : Type} (s : Finset U) (p : U → A → F) (hp : ∀ i, OnLines n (p i)) :
    OnLines n (fun x => ∑ i ∈ s, p i x) := by
  intro x v
  exact sm_sum s (fun i t => p i (x+t • v)) (fun i => hp i x v)

lemma product {U : Type} (s : Finset U) (p : U → A → F) (hp : ∀ i, OnLines n (p i)) :
    OnLines (s.card * n) (fun x => ∏ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty,zero_mul] using (const (A:=A) (1 : F) 0)
  | @insert a s h ih =>
    simp only [prod_insert h,card_insert_of_notMem h,add_mul,one_mul]
    exact ((hp a).mul ih).le (by omega)

end OnLines

/-- A grid address is an assignment of elements of D to the coordinates. -/
abbrev Address (I : Type) {F : Type} (D : Finset F) := I → (D : Type)

def Z (D : Finset F) (t : F) : F := ∏ u ∈ D, (t-u)

def scale (D : Finset F) (c : F) : F := ∏ u ∈ D.erase c, (c-u)⁻¹

/-- One-coordinate Lagrange basis polynomial. -/
def pick (D : Finset F) (c x : F) : F := (∏ u ∈ D.erase c, (x-u)) * scale D c

lemma Z_mem {D : Finset F} {c : F} (hc : c ∈ D) : Z D c = 0 :=
  prod_eq_zero hc (sub_self c)

lemma pick_factor {D : Finset F} {c : F} (hc : c ∈ D) (x : F) :
    pick D c x * (x-c) = Z D x * scale D c := by
  unfold pick Z
  rw [← mul_prod_erase D _ hc]
  ring

lemma pick_eval {D : Finset F} (a b : (D : Type)) :
    pick D a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    unfold pick scale
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro x hx
    have hn : (a : F) ≠ x := (mem_erase.mp hx).1.symm
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hn)
  · rw [ite_eq_right h]
    have hn : (b : F) ≠ (a : F) := fun h' => h (Subtype.ext h'.symm)
    have h0 := pick_factor a.property (b : F)
    rw [Z_mem b.property, zero_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hn)

lemma Z_lines (D : Finset F) (l : A →ₗ[F] F) :
    OnLines D.card (fun x => Z D (l x)) := by
  have h := OnLines.product D (fun u x => l x - u)
    (fun u => (OnLines.lin l).sub (OnLines.const u 1))
  rw [mul_one] at h
  exact h

lemma pick_lines {D : Finset F} (c : (D : Type)) (l : A →ₗ[F] F) :
    OnLines (D.card - 1) (fun x => pick D c (l x)) := by
  have h := OnLines.product (D.erase c) (fun u x => l x - u)
    (fun u => (OnLines.lin l).sub (OnLines.const u 1))
  rw [card_erase_of_mem c.property, mul_one] at h
  exact (h.mul (OnLines.const (scale D c) 0)).le (by omega)

/-- Linear coordinate functions and their grid. -/
structure Axes (I A F : Type) [Field F] [AddCommGroup A] [Module F A] where
  coord : I → A →ₗ[F] F
  pack : (I → F) → A
  read_pack : ∀ (c : I → F) (i : I), coord i (pack c) = c i

namespace Axes

def standard (I F : Type) [Field F] : Axes I (I → F) F where
  coord := fun i => LinearMap.proj i
  pack := id
  read_pack := fun _ _ => rfl

def pair (a : Axes I A F) (b : Axes J B F) : Axes (I ⊕ J) (A × B) F where
  coord := Sum.elim (fun i => (a.coord i).comp (LinearMap.fst F A B))
    (fun j => (b.coord j).comp (LinearMap.snd F A B))
  pack := fun c => (a.pack (c ∘ Sum.inl), b.pack (c ∘ Sum.inr))
  read_pack := by
    intro c i
    cases i with
    | inl i => exact a.read_pack (c ∘ Sum.inl) i
    | inr j => exact b.read_pack (c ∘ Sum.inr) j

def three (a : Axes I A F) : Axes (I ⊕ I ⊕ I) (Triple A) F := a.pair (a.pair a)

variable (a : Axes I A F)

variable {D : Finset F}

def point (c : Address I D) : A := a.pack (fun i => (c i).val)

lemma read (c : Address I D) (i : I) : a.coord i (a.point c) = c i :=
  a.read_pack _ _

variable [Fintype I]

def basis (c : Address I D) (x : A) : F := ∏ i, pick D (c i) (a.coord i x)

lemma basis_line (c : Address I D) :
    OnLines (Fintype.card I * (D.card - 1)) (a.basis c) := by
  have h := OnLines.product univ (fun i x => pick D (c i) (a.coord i x))
    (fun i => pick_lines (c i) (a.coord i))
  rw [card_univ] at h
  exact h

lemma basis_read (b c : Address I D) :
    a.basis b (a.point c) = if b = c then 1 else 0 := by
  simp only [basis,read,pick_eval]
  by_cases h : b = c
  · subst b
    simp
  · rw [ite_eq_right h]
    have hn : ∃ i, b i ≠ c i := by
      by_contra hl
      apply h
      funext i
      exact of_not_not (fun hi => hl ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hn
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def interpolate (w : Address I D → F) (x : A) : F := ∑ b, a.basis b x * w b

theorem interpolate_line (w : Address I D → F) :
    OnLines (Fintype.card I * (D.card - 1)) (a.interpolate w) := by
  apply OnLines.sum univ (fun b x => a.basis b x * w b)
  intro b
  exact ((a.basis_line b).mul (OnLines.const (w b) 0)).le (by omega)

theorem interpolate_read (w : Address I D → F) (c : Address I D) :
    a.interpolate w (a.point c) = w c := by
  simp [interpolate, basis_read]

end Axes

end MaximumTransversals.Scalar.Coset
end
end

-- TestExactLine
section
/-
Full-line interpolation for vector-valued tables. A simultaneously
good set of columns gives the same exceptional parameters for every
coordinate, independently of the output dimension.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    {d : ℕ}

def Pass (d : ℕ) (W : J → A → F) (z : A × A) : Prop :=
  ∀ j, Small d (fun t : F => W j (z.1+t • z.2))

def Approx (d : ℕ) (W : J → A → F) (x : A) (p : J → F) (u : A) : Prop :=
  ∃ g : J → F → F, (∀ j, Small (2*d) (g j)) ∧ (∀ j, g j 0 = p j) ∧
    16*miss (fun t : F => ∀ j, W j (x+t • u) = g j t) ≤ Fintype.card F

def Rows (d : ℕ) (W : J → A → F) (x u v : A) : Prop :=
  16*miss (fun t : F => Pass d W (x+t • v,u)) ≤ Fintype.card F

def Joint (d : ℕ) (W : J → A → F) (x u z : A) : Prop :=
  ∃ p, Approx d W x p u ∧ Approx d W x p z

private theorem ident {f g : F → F} (a : Small d f) (b : Small d g)
    {T : Finset F} (count : T.card = d+1) (e : ∀ t ∈ T, f t = g t) :
    f = g := by
  obtain ⟨p,hp,value⟩ := sm_sub a b
  by_cases hz : p = 0
  · funext t
    apply sub_eq_zero.mp
    exact (value t).symm.trans (by rw [hz,Polynomial.eval_zero])
  · have sub : T ⊆ p.roots.toFinset := by
      intro t ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr
        ((value t).trans (sub_eq_zero.mpr (e t ht))))
    have := (card_le_card sub).trans
      (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
    omega

omit [Fintype F] in
theorem basis {T : Finset F} (count : T.card = d+1) (i : T) :
    Small d (fun t => pick T i t) := by
  simpa [count] using pick_lines i (LinearMap.id : F →ₗ[F] F) 0 1

/-- Each column agreeing with the d+1 rows extends uniquely. -/
theorem interpolate {T : Finset F} (count : T.card = d+1)
    (f : F → F) (hf : Small d f) (t : F) :
    f t = ∑ i : T, pick T i t * f i := by
  let g (t : F) := ∑ i : T, pick T i t * f i
  have sm : Small d g := by
    refine sm_sum (univ : Finset T) (fun i t => pick T i t * f i) fun i => ?_
    exact sm_le (sm_mul (basis count i) (sm_const (f i) 0)) (by omega)
  apply congrFun (ident hf sm count _) t
  intro u hu
  let z : T := ⟨u,hu⟩
  change f z = ∑ i : T, pick T i z * f i
  simp [pick_eval]

theorem unique {W : J → A → F} {x u : A} {p q : J → F}
    (room : 4*d ≤ Fintype.card F)
    (a : Approx d W x p u) (b : Approx d W x q u) : p = q := by
  obtain ⟨f,sf,ef,hf⟩ := a
  obtain ⟨g,sg,eg,hg⟩ := b
  have ne : 0 < Fintype.card F := Fintype.card_pos
  funext j
  rw [← ef j,← eg j]
  apply sub_eq_zero.mp
  apply sm_zero (sm_sub (sf j) (sg j)) (by omega)
    (fun t => (∀ i, W i (x+t • u) = f i t) ∧ (∀ i, W i (x+t • u) = g i t))
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (miss_and _ _))
    omega
  · rintro t ⟨ht,hu⟩
    rw [← ht j,← hu j,sub_self]

/-- The two approximating lines pass through one common vector at zero. -/
theorem plane {W : J → A → F} {x u v : A} (room : 4*d ≤ Fintype.card F)
    (rows : Rows d W x u v) (cols : Rows d W x v u) : Joint d W x u (u+v) := by
  let good (t : F) := Pass d W (x+t • v,u)
  have size : d+1 ≤ (univ.filter good).card := by
    have parts : (univ.filter good).card + miss good = Fintype.card F :=
      (card_filter_add_card_filter_not good).trans card_univ
    have pos : 0 < Fintype.card F := Fintype.card_pos
    change 16*miss good ≤ Fintype.card F at rows
    omega
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq size
  let P (j : J) (s t : F) := ∑ i : T, pick T i t * W j (x+i.val • v+s • u)
  have row (i : T) (j : J) : Small d (fun s : F => W j (x+i.val • v+s • u)) :=
    (mem_filter.mp (sub i.property)).2 j
  have column (s : F) (hs : Pass d W (x+s • u,v)) (t : F) (j : J) :
      W j (x+s • u+t • v) = P j s t := by
    apply (interpolate count (fun t : F => W j (x+s • u+t • v)) (hs j) t).trans
    unfold P
    exact sum_congr rfl fun _ _ => by rw [add_right_comm x]
  refine ⟨fun j => P j 0 0, ?_, ?_⟩
  · refine ⟨fun j s => P j s 0, fun j => ?_, fun _ => rfl, ?_⟩
    · exact sm_sum (univ : Finset T) (fun i s => pick T i 0 * W j (x+i.val • v+s • u))
        fun i => sm_le (sm_mul (sm_const _ 0) (row i j)) (by omega)
    · apply le_trans _ cols
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp ht).2 (fun j => ?_)⟩
      simpa only [zero_smul,add_zero] using column t h 0 j
  · refine ⟨fun j s => P j s s, fun j => ?_, fun _ => rfl, ?_⟩
    · exact sm_sum (univ : Finset T) (fun i s => pick T i s * W j (x+i.val • v+s • u))
        fun i => sm_le (sm_mul (basis count i) (row i j)) (by omega)
    · apply le_trans _ cols
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp ht).2 (fun j => ?_)⟩
      simpa only [smul_add,add_assoc] using column t h t j

end ShortClauses.ExactLine
end
end

-- TestExactPoll
section
/-
A fixed prediction for every base point from full-line success. The
line choices are uniform and include the zero direction. Directional
exceptions are bounded with a denominator independent of the field.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]
  {d : ℕ}

def Tested (d : ℕ) (W : J → A → F) : Prop :=
  4096*miss (Pass d W) ≤ Fintype.card (A × A)

def predict (d : ℕ) (W : J → A → F) (x : A) : J → F :=
  if h : ∃ p, Cost (Approx d W x p) 2 then h.choose else fun _ => 0

private theorem covers {Y : Type} [Fintype Y] {p q : Y → Prop}
    (h : ∀ y, p y → q y) : miss q ≤ miss p :=
  card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp hy).2 (h y a)⟩

private theorem vary {Y : Type} [Fintype Y] (p : Y × Y → Prop) :
    miss p = ∑ y, miss (fun z => p (y,z)) := by
  simp only [miss_sum,Fintype.sum_prod_type]

private theorem row_mass {W : J → A → F} (x : A) (large : 4096 ≤ Fintype.card F)
    (test : Tested d W) : Cost (fun z : A × A => Rows d W x z.1 z.2) 1 := by
  let R (z : A × A) (t : F) := Pass d W (x+t • z.2,z.1)
  let n (z : A × A) := miss (R z)
  have bound : 4096 * ∑ z, n z ≤
      Fintype.card F * Fintype.card (A × A) + 4096 * Fintype.card (A × A) := by
    have swap : ∑ z, n z = ∑ t : F, miss (fun z => R z t) := by
      simp only [n,miss_sum]
      exact sum_comm
    rw [swap,mul_sum]
    calc
      _ ≤ ∑ t : F, (Fintype.card (A × A) +
          if t = 0 then 4096*Fintype.card (A × A) else 0) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t = 0
        · rw [ite_eq_left ht]
          exact (Nat.mul_le_mul_left 4096 (card_le_univ _)).trans (Nat.le_add_left _ _)
        · rw [ite_eq_right ht,add_zero]
          let e := (Equiv.prodComm A A).trans (Equiv.prodCongr (rayEquiv x t ht) (Equiv.refl A))
          exact (Nat.mul_le_mul_left _ (miss_bij e (Pass d W)).le).trans test
      _ = _ := by simp [sum_add_distrib]
  let ok (z : A × A) := 16*n z ≤ Fintype.card F
  have high : Fintype.card F * miss ok ≤ 16 * ∑ z, n z := by
    rw [miss_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro z _
    by_cases h : ok z
    · simp [h]
    · rw [ite_eq_left h,mul_one]
      exact le_of_not_ge h
  change 64 * miss ok ≤ 1 * Fintype.card (A × A)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F by omega)
  nlinarith only [bound,high,Nat.mul_le_mul_right (Fintype.card (A × A)) large,
    Nat.zero_le (Fintype.card (A × A))]

private theorem fixLeft (p : A × A → Prop) (h : Cost p 2) :
    ∃ u, Cost (fun v => p (u,v)) 2 := by
  by_contra! fail
  have bad : ∑ _u : A, 2 * Fintype.card A <
      ∑ u, 64 * miss (fun v => p (u,v)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun u _ => lt_of_not_ge (fail u)
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,← mul_sum,← vary] at bad
  unfold Cost at h
  rw [Fintype.card_prod] at h
  nlinarith only [bad,h]

/-- At every specified point the same predictor works for all predicates
that meet the line hypothesis. It is determined by the table alone. -/
theorem decided {W : J → A → F} (x : A) (large : 4096 ≤ Fintype.card F)
    (room : 4*d ≤ Fintype.card F) (test : Tested d W) :
    Cost (Approx d W x (predict d W x)) 2 := by
  have h₁ := row_mass x large test
  have h₂ := h₁.bij (Equiv.prodComm A A)
  obtain ⟨u,ok⟩ := fixLeft _ (h₁.and h₂)
  have both : Cost (fun v => Joint d W x u (u+v)) 2 := by
    exact (Nat.mul_le_mul_left _ (covers (p := fun v => Rows d W x u v ∧ Rows d W x v u) fun _ h => plane room h.1 h.2)).trans ok
  obtain ⟨v,p,a,_⟩ := both.witness (by decide)
  have enough : Cost (Approx d W x p) 2 := by
    unfold Cost
    rw [← miss_bij (Equiv.addLeft u) (Approx d W x p)]
    refine (Nat.mul_le_mul_left _ (covers ?_)).trans both
    intro w h
    obtain ⟨q,b,c⟩ := h
    rw [unique room a b]
    exact c
  have ex : ∃ p, Cost (Approx d W x p) 2 := ⟨p,enough⟩
  rw [predict,dite_eq_left ex]
  exact ex.choose_spec

end ShortClauses.ExactLine
end
end
