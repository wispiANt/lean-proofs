module

public import Transversals.Lines
public import Transversals.Clauses

@[expose] public section

-- CosetSound
section
/-
Scalar soundness from predictions on uniformly random lines.
A single choice of direction works for all six univariate checks
at the prescribed grid point. A different direction is allowed for
each grid point. Predicted wire values remain common to all checks.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]
  {d k : ℕ}

/-- A successful direction at the base point x has a polynomial of degree
≤2d giving the predicted value and missing at most 1/16 of the line. -/
def Good (d : ℕ) (W pred : A → F) (x v : A) : Prop :=
  ∃ f : F → F, Small (2*d) f ∧ f 0 = pred x ∧
    16 * (univ.filter fun t : F => W (x+t • v) ≠ f t).card ≤ Fintype.card F

/-- Uniform guarantee at every base point, including the zero direction
in the denominator when counting exceptional directions. -/
def Predicts (d : ℕ) (W pred : A → F) : Prop :=
  ∀ x : A, 64 * (univ.filter fun v : A => ¬Good d W pred x v).card ≤ Fintype.card A

lemma Predicts.cost {W pred : A → F} (h : Predicts d W pred) (x : A) :
    Cost (Good d W pred x) 1 := by
  unfold Cost
  rw [one_mul]
  exact h x

/-- Passing the scalar equation at a pair (X,L). -/
def Accepts (H : Triple A → F → F → F → F) (f : A → F)
    (R : Triple A × Triple A → F) (p : Triple A × Triple A) : Prop :=
  H p.1 (f p.1.1) (f p.1.2.1) (f p.1.2.2) = R (p.1,p.2+p.1) - R p

/-- Shearing the two direction vectors preserves the uniform law. -/
def shear (Y : Type) [AddCommGroup Y] : Y × Y ≃ Y × Y where
  toFun p := (p.1,p.2+p.1)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by simp
  right_inv p := by simp

omit [Field F] in
lemma as_cost4 {p : F → Prop} (hp : 16 * miss p ≤ Fintype.card F) : Cost p 4 := by
  unfold Cost
  omega

omit [Field F] in
lemma as_cost8 {p : F → Prop} (hp : 8 * miss p ≤ Fintype.card F) : Cost p 8 := by
  unfold Cost
  omega

lemma strict_majority {p : F → Prop} (hp : Cost p 28) : 2 * miss p < Fintype.card F := by
  have h : 0 < Fintype.card F := Fintype.card_pos
  unfold Cost at hp
  omega

omit [Fintype F] in
/-- The two R calls can be parametrized through exactly the same base point.
Only one translation invariance, that for the requested X, is needed. -/
lemma along {Y : Type} [AddCommGroup Y] [Module F Y] (R : Y × Y → F)
    (X : Y) (hinv : ∀ a b, R (a,b+X) = R (a,b)) (V B : Y) (t : F) :
    R (X+t • V, t • B + (X+t • V)) = R (X+t • V, t • (B+V)) := by
  rw [smul_add, ← hinv (X+t • V) (t • B + t • V)]
  rw [add_assoc, add_comm X]

variable {f pred : A → F} {R guess : Triple A × Triple A → F}
  {H : Triple A → F → F → F → F}

omit [Fintype A] in
/-- If five scalar approximations and the scalar identity hold on most
points of these lines, the decoded gate holds at X. -/
lemma sound_on_rays (hk : Restricted k (2*d) H)
    (hb : 2*(k+4*d) ≤ Fintype.card F)
    (X : Triple A) (hinv : ∀ a b, R (a,b+X) = R (a,b))
    (V B : Triple A)
    (ht : 8 * miss (fun t : F => Accepts H f R ((X,0) + t • (V,B))) ≤ Fintype.card F)
    (h₁ : Good d f pred X.1 V.1)
    (h₂ : Good d f pred X.2.1 V.2.1)
    (h₃ : Good d f pred X.2.2 V.2.2)
    (h₄ : Good d R guess (X,0) (V,B))
    (h₅ : Good d R guess (X,0) (V,B+V)) :
    H X (pred X.1) (pred X.2.1) (pred X.2.2) = 0 := by
  obtain ⟨a,ha,ea,ca⟩ := h₁
  obtain ⟨b,hb',eb,cb⟩ := h₂
  obtain ⟨c,hc,ec,cc⟩ := h₃
  obtain ⟨u,hu,eu,cu⟩ := h₄
  obtain ⟨v,hv,ev,cv⟩ := h₅
  have c₁ : Cost (fun t => f (X.1+t • V.1) = a t) 4 := as_cost4 ca
  have c₂ : Cost (fun t => f (X.2.1+t • V.2.1) = b t) 4 := as_cost4 cb
  have c₃ : Cost (fun t => f (X.2.2+t • V.2.2) = c t) 4 := as_cost4 cc
  have c₄ : Cost (fun t => R ((X,0)+t • (V,B)) = u t) 4 := as_cost4 cu
  have c₅ : Cost (fun t => R ((X,0)+t • (V,B+V)) = v t) 4 := as_cost4 cv
  have hmaj := strict_majority
    ((as_cost8 ht).and (c₁.and (c₂.and (c₃.and (c₄.and c₅)))))
  have hh : Small (k+4*d) (fun t => H (X+t • V) (a t) (b t) (c t) - (v t - u t)) :=
    sm_sub (sm_le (hk X V a b c ha hb' hc) (by omega))
      (sm_le (sm_sub hv hu) (by omega))
  have hz := sm_zero hh hb _ hmaj (by
    rintro t ⟨pass,af,bf,cf,uf,vf⟩
    change H (X+t • V) (f (X.1+t • V.1)) (f (X.2.1+t • V.2.1))
      (f (X.2.2+t • V.2.2)) =
        R (X+t • V, (0+t • B) + (X+t • V)) - R ((X,0)+t • (V,B)) at pass
    rw [af,bf,cf,uf,zero_add,along R X hinv V B t] at pass
    change R (X+t • V,0+t • (B+V)) = v t at vf
    rw [zero_add] at vf
    exact sub_eq_zero.mpr (pass.trans (by rw [vf])))
  simpa only [zero_smul,add_zero,ea,eb,ec,ev,eu,sub_self,sub_zero] using hz

/-- Soundness of the scalar coset test at every prescribed point whose
translation of the second R argument is invisible. -/
theorem sound (hQ : 32 ≤ Fintype.card F) (hb : 2*(k+4*d) ≤ Fintype.card F)
    (hk : Restricted k (2*d) H) (hf : Predicts d f pred) (hr : Predicts d R guess)
    (hp : 16 * (univ.filter fun p => ¬ Accepts H f R p).card ≤
          Fintype.card (Triple A × Triple A))
    (X : Triple A) (hinv : ∀ a b, R (a,b+X) = R (a,b)) :
    H X (pred X.1) (pred X.2.1) (pred X.2.2) = 0 := by
  have ht := many_rays (Accepts H f R) hp (X,0) hQ
  have h₁ := ((hf.cost X.1).fst (A × A)).fst (Triple A)
  have h₂ := (((hf.cost X.2.1).fst A).snd A).fst (Triple A)
  have h₃ := (((hf.cost X.2.2).snd A).snd A).fst (Triple A)
  have h₄ := hr.cost (X,0)
  have h₅ := h₄.bij (shear (Triple A))
  obtain ⟨⟨V,B⟩,ht,h₁,h₂,h₃,h₄,h₅⟩ :=
    (ht.and (h₁.and (h₂.and (h₃.and (h₄.and h₅))))).witness (by decide)
  exact sound_on_rays hk hb X hinv V B ht h₁ h₂ h₃ h₄ h₅

end MaximumTransversals.Scalar.Coset
end
end

-- CosetSplit
section
/-
A degree-preserving finite-grid quotient certificate without multivariate
division. The proof factors a single coordinate in each basis term.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A B I J : Type} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {m n : ℕ}

variable [Fintype I] {D : Finset F} {a : Axes I A F} {U V : A → F}

/-- The degree parameter bounds the quotients, before multiplication by Z. -/
def Split (D : Finset F) (a : Axes I A F) (n : ℕ) (U : A → F) : Prop :=
  ∃ g : I → A → F, (∀ i, OnLines n (g i)) ∧
    ∀ x, U x = ∑ i, Z D (a.coord i x) * g i x

namespace Split

lemma le (h : Split D a m U) (hm : m ≤ n) : Split D a n U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g,fun i => (hg i).le hm,e⟩

lemma zero (D : Finset F) (a : Axes I A F) (n : ℕ) : Split D a n (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => OnLines.const 0 n, fun _ => by simp⟩

lemma add (hu : Split D a n U) (hv : Split D a n V) : Split D a n (fun x => U x + V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  obtain ⟨f,hf,ef⟩ := hv
  refine ⟨fun i x => g i x + f i x,fun i => (hg i).add (hf i),?_⟩
  intro x
  simp only [eg,ef,mul_add,sum_add_distrib]

lemma sub (hu : Split D a n U) (hv : Split D a n V) : Split D a n (fun x => U x - V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  obtain ⟨f,hf,ef⟩ := hv
  refine ⟨fun i x => g i x - f i x,fun i => (hg i).sub (hf i),?_⟩
  intro x
  simp only [eg,ef,mul_sub,sum_sub_distrib]

lemma mul (hu : Split D a m U) (hv : OnLines n V) :
    Split D a (m+n) (fun x => U x * V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  refine ⟨fun i x => g i x * V x,fun i => (hg i).mul hv,?_⟩
  intro x
  simp only [eg,sum_mul,mul_assoc]

lemma sum {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Split D a n (p i)) :
    Split D a n (fun x => ∑ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero D a n)
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (hp i).add ih

lemma single (a : Axes I A F) (j : I) (hv : OnLines n V) :
    Split D a n (fun x => Z D (a.coord j x) * V x) := by
  refine ⟨fun i => if i = j then V else fun _ => 0, ?_, ?_⟩
  · intro i
    by_cases h : i = j
    · simpa only [ite_eq_left h] using hv
    · simpa only [ite_eq_right h] using OnLines.const (A:=A) (0:F) n
  · intro x
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp
    · intro i _ h
      simp [h]

end Split

/-- U of degree n has the prescribed expansion after subtracting its
value at a grid point c and multiplying by that point's basis monomial. -/
structure Fits (a : Axes I A F) (c : Address I D) (n : ℕ) (U : A → F) : Prop where
  degree : OnLines n U
  quot : Split D a (Fintype.card I * (D.card - 1) - D.card + n)
    (fun x => a.basis c x * (U x - U (a.point c)))

namespace Fits
variable {c : Address I D}

lemma le (hu : Fits a c m U) (hm : m ≤ n) : Fits a c n U :=
  ⟨hu.degree.le hm,hu.quot.le (Nat.add_le_add_left hm _)⟩

lemma const (u : F) (n : ℕ) : Fits a c n (fun _ => u) := by
  refine ⟨OnLines.const _ _,?_⟩
  simp only [sub_self,mul_zero]
  exact Split.zero _ _ _

lemma add (hu : Fits a c n U) (hv : Fits a c n V) :
    Fits a c n (fun x => U x + V x) := by
  refine ⟨hu.degree.add hv.degree,?_⟩
  have he : (fun x => a.basis c x * ((U x + V x) - (U (a.point c) + V (a.point c)))) =
      (fun x => a.basis c x * (U x - U (a.point c)) + a.basis c x * (V x - V (a.point c))) := by
    funext x
    ring
  rw [he]
  exact hu.quot.add hv.quot

lemma sub (hu : Fits a c n U) (hv : Fits a c n V) :
    Fits a c n (fun x => U x - V x) := by
  refine ⟨hu.degree.sub hv.degree,?_⟩
  have he : (fun x => a.basis c x * ((U x - V x) - (U (a.point c) - V (a.point c)))) =
      (fun x => a.basis c x * (U x - U (a.point c)) - a.basis c x * (V x - V (a.point c))) := by
    funext x
    ring
  rw [he]
  exact hu.quot.sub hv.quot

lemma mul (hu : Fits a c m U) (hv : Fits a c n V) :
    Fits a c (m+n) (fun x => U x * V x) := by
  refine ⟨hu.degree.mul hv.degree,?_⟩
  have he : (fun x => a.basis c x * (U x * V x - U (a.point c) * V (a.point c))) =
      (fun x => a.basis c x * (U x - U (a.point c)) * V x +
                a.basis c x * (V x - V (a.point c)) * U (a.point c)) := by
    funext x
    ring
  rw [he]
  exact ((hu.quot.mul hv.degree).le (by omega)).add
    ((hv.quot.mul (OnLines.const (U (a.point c)) 0)).le (by omega))

lemma sum {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Fits a c n (p i)) :
    Fits a c n (fun x => ∑ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (a:=a) (c:=c) 0 n)
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (hp i).add ih

lemma product {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Fits a c n (p i)) :
    Fits a c (s.card * n) (fun x => ∏ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty,zero_mul] using (const (a:=a) (c:=c) 1 0)
  | @insert i s h ih =>
    simp only [prod_insert h,card_insert_of_notMem h,add_mul,one_mul]
    exact ((hp i).mul ih).le (by omega)

/-- Pull out factor j from the basis. It pairs with the coordinate
difference to give a scalar multiple of Z. -/
lemma coord (a : Axes I A F) (c : Address I D) (j : I) :
    Fits a c 1 (fun x => a.coord j x) := by
  refine ⟨OnLines.lin _,?_⟩
  let rest := fun x => ∏ i ∈ univ.erase j, pick D (c i) (a.coord i x)
  have hr : OnLines ((Fintype.card I - 1) * (D.card - 1)) rest := by
    have h := OnLines.product (univ.erase j) (fun i x => pick D (c i) (a.coord i x))
      (fun i => pick_lines (c i) (a.coord i))
    rw [card_erase_of_mem (mem_univ j), card_univ] at h
    exact h
  have he : (fun x => a.basis c x * (a.coord j x - a.coord j (a.point c))) =
      (fun x => Z D (a.coord j x) * (rest x * scale D (c j))) := by
    funext x
    rw [a.read]
    unfold Axes.basis
    rw [← mul_prod_erase univ _ (mem_univ j)]
    change pick D (c j) (a.coord j x) * rest x * (a.coord j x - (c j).val) = _
    rw [mul_right_comm, pick_factor (c j).property]
    ring
  rw [he]
  apply (Split.single a j (hr.mul (OnLines.const (scale D (c j)) 0))).le
  rw [Nat.sub_mul, Nat.one_mul]
  omega

lemma pick_coord (a : Axes I A F) (c : Address I D) (j : I) (b : (D : Type)) :
    Fits a c (D.card-1) (fun x => pick D b (a.coord j x)) := by
  have h := product (D.erase b) (fun u x => a.coord j x - u)
    (fun u => (coord a c j).sub (const u 1))
  rw [card_erase_of_mem b.property,mul_one] at h
  exact (h.mul (const (scale D b) 0)).le (by omega)

/-- A wire table read on one component of the larger address. -/
lemma interpolate [Fintype J] (b : Axes J B F) (w : Address J D → F) (p : A → B)
    (hp : ∀ j, ∃ i, ∀ x, b.coord j (p x) = a.coord i x) :
    Fits a c (Fintype.card J * (D.card-1)) (fun x => b.interpolate w (p x)) := by
  apply sum univ (fun d x => b.basis d (p x) * w d)
  intro d
  have h : Fits a c (Fintype.card J * (D.card-1)) (fun x => b.basis d (p x)) := by
    rw [← card_univ]
    apply product univ (fun j x => pick D (d j) (b.coord j (p x)))
    intro j
    obtain ⟨i,hi⟩ := hp j
    simp only [hi]
    exact pick_coord a c i (d j)
  exact (h.mul (const (w d) 0)).le (by omega)

end Fits

end MaximumTransversals.Scalar.Coset
end
end

-- CosetKey
section
/-
Store the second argument by its coordinatewise vanishing-polynomial
values. This enforces the required invariance even on dishonest tables.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    {D : Finset F} {a : Axes I A F} {d k n : ℕ}

def AdditiveZ (D : Finset F) : Prop := ∀ t u, Z D (t+u) = Z D t + Z D u

/-- Coordinatewise key for the second half of a certificate address. -/
def key (a : Axes I A F) (D : Finset F) (L : A) : A :=
  a.pack (fun i => Z D (a.coord i L))

def keyed (a : Axes I A F) (D : Finset F) (raw : A × A → F) (p : A × A) : F :=
  raw (p.1,key a D p.2)

/-- Any raw table automatically has the desired periodicity after keying. -/
theorem invariant (a : Axes I A F) (ha : AdditiveZ D) (raw : A × A → F)
    (c : Address I D) (X L : A) :
    keyed a D raw (X,L + a.point c) = keyed a D raw (X,L) := by
  have he : key a D (L + a.point c) = key a D L := by
    unfold key
    congr 1
    funext i
    rw [map_add,a.read,ha,Z_mem (c i).property,add_zero]
  exact congrArg (fun y => raw (X,y)) he

/-- Each quotient contributes one low-degree summand to the keyed
certificate. No low-degree condition is required of the raw table. -/
lemma certify [Fintype I] {U : A → F} (h : Split D a n U) (ha : AdditiveZ D) :
    ∃ raw : A × A → F, OnLines (n+D.card) (keyed a D raw) ∧
      ∀ X L, U X = keyed a D raw (X,L+X) - keyed a D raw (X,L) := by
  obtain ⟨g,hg,e⟩ := h
  let raw := fun p : A × A => ∑ i, g i p.1 * a.coord i p.2
  have hr : keyed a D raw = fun p => ∑ i, g i p.1 * Z D (a.coord i p.2) := by
    funext p
    simp only [keyed,raw,key,Axes.read_pack]
  refine ⟨raw,?_,?_⟩
  · rw [hr]
    apply OnLines.sum univ (fun i (p : A × A) => g i p.1 * Z D (a.coord i p.2))
    intro i p q
    exact sm_mul (hg i p.1 q.1) (Z_lines D (a.coord i) p.2 q.2)
  · intro X L
    rw [hr,e,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_add,ha]
    ring

/-- The gate test specialized to a keyed second address on an arbitrary
finite grid with additive vanishing polynomial. -/
theorem keyed_sound [Fintype F] [Fintype A]
    (a : Axes I A F) (ha : AdditiveZ D)
    {H : Triple A → F → F → F → F} {f pred : A → F}
    {raw guess : Triple A × Triple A → F}
    (hQ : 32 ≤ Fintype.card F) (hb : 2*(k+4*d) ≤ Fintype.card F)
    (hk : Restricted k (2*d) H) (hf : Predicts d f pred)
    (hr : Predicts d (keyed a.three D raw) guess)
    (hp : 16 * (univ.filter fun p => ¬ Accepts H f (keyed a.three D raw) p).card ≤
          Fintype.card (Triple A × Triple A))
    (c : Address (I ⊕ I ⊕ I) D) :
    H (a.three.point c) (pred (a.three.point c).1)
      (pred (a.three.point c).2.1) (pred (a.three.point c).2.2) = 0 :=
  sound hQ hb hk hf hr hp (a.three.point c) (invariant a.three ha raw c)

end MaximumTransversals.Scalar.Coset
end
end

-- CosetRules
section
/-
A local rule is a quadratic containing an input square and a product
of the predecessor wires. Interpolate one rule per grid triple.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [AddCommGroup A] [Module F A] {D : Finset F}
    {d k n : ℕ}

structure Rule (F : Type) where
  c₀ : F
  c₁ : F
  c₂ : F
  c₃ : F
  c₄ : F
  c₅ : F

namespace Rule

def eval (C : Rule F) (x y z : F) : F :=
  C.c₀ + C.c₁*x + C.c₂*y + C.c₃*z + C.c₄*x*x + C.c₅*y*z

lemma small (C : Rule F) {x y z : F → F}
    (hx : Small n x) (hy : Small n y) (hz : Small n z) :
    Small (2*n) (fun t => C.eval (x t) (y t) (z t)) :=
  sm_add (sm_add (sm_add (sm_add (sm_add
    (sm_const C.c₀ _)
    (sm_le (sm_mul (sm_const C.c₁ 0) hx) (by omega)))
    (sm_le (sm_mul (sm_const C.c₂ 0) hy) (by omega)))
    (sm_le (sm_mul (sm_const C.c₃ 0) hz) (by omega)))
    (sm_le (sm_mul (sm_mul (sm_const C.c₄ 0) hx) hx) (by omega)))
    (sm_le (sm_mul (sm_mul (sm_const C.c₅ 0) hy) hz) (by omega))

variable [Fintype I]

lemma fits (C : Rule F) {x y z : A → F} {a : Axes I A F} {c : Address I D}
    (hx : Fits a c n x) (hy : Fits a c n y) (hz : Fits a c n z) :
    Fits a c (2*n) (fun t => C.eval (x t) (y t) (z t)) :=
  Fits.add (Fits.add (Fits.add (Fits.add (Fits.add
    (Fits.const C.c₀ _)
    (Fits.le (Fits.mul (Fits.const C.c₁ 0) hx) (by omega)))
    (Fits.le (Fits.mul (Fits.const C.c₂ 0) hy) (by omega)))
    (Fits.le (Fits.mul (Fits.const C.c₃ 0) hz) (by omega)))
    (Fits.le (Fits.mul (Fits.mul (Fits.const C.c₄ 0) hx) hx) (by omega)))
    (Fits.le (Fits.mul (Fits.mul (Fits.const C.c₅ 0) hy) hz) (by omega))

end Rule

abbrev Tr (I : Type) := I ⊕ I ⊕ I
abbrev Data (I : Type) {F : Type} (D : Finset F) := Address (Tr I) D → Rule F

def first (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inl i)
def second (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inr (Sum.inl i))
def third (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inr (Sum.inr i))

/-- The gate equations read on the finite grid, before interpolation. -/
def Satisfies (C : Data I D) (w : Address I D → F) : Prop :=
  ∀ c, (C c).eval (w (first c)) (w (second c)) (w (third c)) = 0

def readback (a : Axes I A F) (p : A → F) (c : Address I D) : F := p (a.point c)

variable [Fintype I]

/-- The extension is the linear combination of the individual rules
using the Lagrange basis, equivalently interpolating their coefficients. -/
def extend (a : Axes I A F) (C : Data I D) (X : Triple A) (x y z : F) : F :=
  ∑ c, a.three.basis c X * (C c).eval x y z

lemma extend_read (a : Axes I A F) (C : Data I D) (c : Address (Tr I) D) (x y z : F) :
    extend a C (a.three.point c) x y z = (C c).eval x y z := by
  simp [extend, Axes.basis_read]

lemma extend_restricted (a : Axes I A F) (C : Data I D) (n : ℕ) :
    Restricted (Fintype.card (Tr I) * (D.card-1)) n (extend a C) := by
  intro X V f g l hf hg hl
  exact sm_sum univ (fun c t => a.three.basis c (X+t • V) * (C c).eval (f t) (g t) (l t))
    (fun c => sm_mul (a.three.basis_line c X V) ((C c).small hf hg hl))

def inserted (a : Axes I A F) (C : Data I D) (f : A → F) (X : Triple A) : F :=
  extend a C X (f X.1) (f X.2.1) (f X.2.2)

/-- The quotient proof for an honest wire table. For each c, the rule
after substitution vanishes at c. Thus its difference from its value at c
is just that rule, and the coordinate factorization in Fits applies. -/
theorem quotients (a : Axes I A F) {C : Data I D} {w : Address I D → F}
    (h : Satisfies C w) :
    Split D a.three (Fintype.card (Tr I) * (D.card-1) - D.card +
                     2 * (Fintype.card I * (D.card-1)))
      (inserted a C (a.interpolate w)) := by
  let f := a.interpolate w
  let U := fun c (X : Triple A) => (C c).eval (f X.1) (f X.2.1) (f X.2.2)
  apply Split.sum univ (fun c X => a.three.basis c X * U c X)
  intro c
  have hx : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.1) :=
    Fits.interpolate a w Prod.fst (fun j => ⟨Sum.inl j, fun _ => rfl⟩)
  have hy : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.2.1) :=
    Fits.interpolate a w (fun X : Triple A => X.2.1)
      (fun j => ⟨Sum.inr (Sum.inl j), fun _ => rfl⟩)
  have hz : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.2.2) :=
    Fits.interpolate a w (fun X : Triple A => X.2.2)
      (fun j => ⟨Sum.inr (Sum.inr j), fun _ => rfl⟩)
  have hu : Fits a.three c (2 * (Fintype.card I * (D.card-1))) (U c) :=
    (C c).fits hx hy hz
  have h0 : U c (a.three.point c) = 0 := by
    change (C c).eval (a.interpolate w (a.point (first c)))
      (a.interpolate w (a.point (second c))) (a.interpolate w (a.point (third c))) = 0
    rw [Axes.interpolate_read,Axes.interpolate_read,Axes.interpolate_read]
    exact h c
  simpa only [h0, sub_zero] using hu.quot

end MaximumTransversals.Scalar.Coset
end
end

-- CosetCertificate
section
/-
Completeness and soundness of the scalar gate equation. Only the
vanishing polynomial must be additive. The field need not be identified
with a particular vector representation of an extension field.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    [Fintype I] {D : Finset F} {d : ℕ}

def wireDeg (I : Type) [Fintype I] {F : Type} (D : Finset F) : ℕ :=
  Fintype.card I * (D.card-1)

def coeffDeg (I : Type) [Fintype I] {F : Type} (D : Finset F) : ℕ :=
  Fintype.card (Tr I) * (D.card-1)

/-- For one wire table the interpolant is fixed before a predicate
is specified. Only the raw certificate depends on the predicate. -/
theorem honest (a : Axes I A F) (ha : AdditiveZ D)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (w : Address I D → F) :
    readback a (a.interpolate w) = w ∧ OnLines d (a.interpolate w) ∧
    ∀ C : Data I D, Satisfies C w →
      ∃ raw : Triple A × Triple A → F,
        OnLines d (keyed a.three D raw) ∧
        ∀ p, Accepts (extend a C) (a.interpolate w) (keyed a.three D raw) p := by
  refine ⟨funext (a.interpolate_read w), (a.interpolate_line w).le hw, ?_⟩
  intro C h
  obtain ⟨raw,ho,hr⟩ := certify (quotients a h) ha
  exact ⟨raw,ho.le hg,fun p => hr p.1 p.2⟩

/-- Predicted wire values satisfy every grid equation. There is a
single readback function, independent of the predicate. -/
theorem detected [Fintype F] [Fintype A] (a : Axes I A F) (ha : AdditiveZ D)
    (hQ : 32 ≤ Fintype.card F) (hb : 2*(coeffDeg I D+4*d) ≤ Fintype.card F)
    {C : Data I D} {f pred : A → F} {raw guess : Triple A × Triple A → F}
    (hf : Predicts d f pred) (hr : Predicts d (keyed a.three D raw) guess)
    (hp : 16 * (univ.filter fun p =>
      ¬ Accepts (extend a C) f (keyed a.three D raw) p).card ≤
        Fintype.card (Triple A × Triple A)) :
    Satisfies C (readback a pred) := by
  intro c
  have he := keyed_sound a ha hQ hb (extend_restricted a C (2*d)) hf hr hp c
  rw [extend_read] at he
  exact he

def degree (m : ℕ) : ℕ := (3*m)^2-1

omit [Field F] in
theorem dimensions [Fintype F] (I : Type) [Fintype I] {m : ℕ}
    (hi : Fintype.card I = m) (hd : D.card = m) (hm : 1 ≤ m)
    (hsize : 100 * degree m ≤ Fintype.card F) :
    wireDeg I D ≤ degree m ∧
    coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ degree m ∧
    32 ≤ Fintype.card F ∧ 2*(coeffDeg I D+4*degree m) ≤ Fintype.card F := by
  have h₁ : wireDeg I D ≤ m*m := by
    unfold wireDeg
    rw [hi,hd]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h₂ : coeffDeg I D ≤ 3*(m*m) := by
    unfold coeffDeg Tr
    rw [Fintype.card_sum,Fintype.card_sum,hi,hd]
    calc
      _ ≤ (m+(m+m))*m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have h₃ : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  have hdg : degree m = 9*(m*m) - 1 := by
    unfold degree
    rw [show (3*m)^2 = 9*(m*m) by ring]
  omega

/-- The parameter choice in the additive-grid construction. -/
theorem scalar_test [Fintype F] [Fintype A]
    (a : Axes I A F) (ha : AdditiveZ D) {m : ℕ}
    (hi : Fintype.card I = m) (hd : D.card = m) (hm : 1 ≤ m)
    (hsize : 100 * degree m ≤ Fintype.card F) :
    (∀ w : Address I D → F, readback a (a.interpolate w) = w ∧
      OnLines (degree m) (a.interpolate w) ∧
      ∀ C : Data I D, Satisfies C w →
        ∃ raw : Triple A × Triple A → F,
          OnLines (degree m) (keyed a.three D raw) ∧
          ∀ p, Accepts (extend a C) (a.interpolate w) (keyed a.three D raw) p) ∧
    (∀ (C : Data I D) (f pred : A → F) (raw guess : Triple A × Triple A → F),
      Predicts (degree m) f pred → Predicts (degree m) (keyed a.three D raw) guess →
      16 * (univ.filter fun p =>
        ¬ Accepts (extend a C) f (keyed a.three D raw) p).card ≤
          Fintype.card (Triple A × Triple A) →
      Satisfies C (readback a pred)) := by
  obtain ⟨hw,hg,hQ,hb⟩ := dimensions I hi hd hm hsize
  exact ⟨honest a ha hw hg, fun _ _ _ _ _ hf hr hp => detected a ha hQ hb hf hr hp⟩

end MaximumTransversals.Scalar.Coset
end
end

-- CosetBit
section
/-
Field representation of a Boolean symbol.
-/

namespace MaximumTransversals.Scalar.Coset

def bit (F : Type) [Field F] (b : Bool) : F := if b then 1 else 0

lemma bit_injective (F : Type) [Field F] : Function.Injective (bit F) := by
  intro b c h
  cases b <;> cases c <;> simp [bit] at *

end MaximumTransversals.Scalar.Coset
end

-- CosetNet
section
/-
Straight-line computations on named wire addresses. The extension
invariant supports arbitrary fan-out via a single shared wire.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F B A : Type} [Field F]

namespace Rule

def boolean (F : Type) [Field F] : Rule F := ⟨0,-1,0,0,1,0⟩
def constant (F : Type) [Field F] (b : Bool) : Rule F := ⟨-bit F b,1,0,0,0,0⟩
def require (F : Type) [Field F] : Rule F := ⟨-1,0,1,0,0,0⟩

/-- Bilinear interpolation of a two-input truth table. -/
def operation (F : Type) [Field F] (op : Bool → Bool → Bool) : Rule F :=
  let a := bit F (op false false)
  let b := bit F (op true false)
  let c := bit F (op false true)
  let d := bit F (op true true)
  ⟨-a,1,a-b,a-c,0,b+c-a-d⟩

lemma boolean_iff (x y z : F) :
    (boolean F).eval x y z = 0 ↔ ∃ b : Bool, x = bit F b := by
  have he : (boolean F).eval x y z = x * (x-1) := by
    unfold eval boolean
    ring
  rw [he,mul_eq_zero,sub_eq_zero]
  simp [bit]

lemma constant_iff (x y z : F) (b : Bool) :
    (constant F b).eval x y z = 0 ↔ x = bit F b := by
  have he : (constant F b).eval x y z = x - bit F b := by
    unfold eval constant
    ring
  rw [he,sub_eq_zero]

lemma require_iff (x y z : F) :
    (require F).eval x y z = 0 ↔ y = 1 := by
  have he : (require F).eval x y z = y - 1 := by
    unfold eval require
    ring
  rw [he,sub_eq_zero]

lemma operation_iff (op : Bool → Bool → Bool) (x : F) (b c : Bool) :
    (operation F op).eval x (bit F b) (bit F c) = 0 ↔ x = bit F (op b c) := by
  have he : (operation F op).eval x (bit F b) (bit F c) = x - bit F (op b c) := by
    cases b <;> cases c <;> simp only [eval,operation,bit,Bool.false_eq_true,ite_true,ite_false] <;> ring
  rw [he,sub_eq_zero]

/-- Every pair of field inputs gives a legal output, even before
the Boolean interpretation of the predecessor wires is known. -/
lemma operation_exists (op : Bool → Bool → Bool) (y z : F) :
    ∃ x, (operation F op).eval x y z = 0 := by
  refine ⟨-((operation F op).eval 0 y z),?_⟩
  unfold eval operation
  ring

end Rule

structure Node (B F : Type) where
  y : B
  z : B
  test : Rule F

structure Plan (B F : Type) where
  used : Finset B
  row : B → Node B F
  closed : ∀ i ∈ used, (row i).y ∈ used ∧ (row i).z ∈ used

namespace Plan

def Model (P : Plan B F) (w : B → F) : Prop :=
  ∀ i ∈ P.used, (P.row i).test.eval (w i) (w (P.row i).y) (w (P.row i).z) = 0

def Stable (P Q : Plan B F) : Prop :=
  P.used ⊆ Q.used ∧ (∀ w, Q.Model w → P.Model w) ∧
    ∀ w, P.Model w → ∃ v, Q.Model v ∧ ∀ i ∈ P.used, v i = w i

namespace Stable

variable {P Q R : Plan B F}

lemma refl (P : Plan B F) : Stable P P :=
  ⟨Subset.rfl,fun _ h => h,fun w h => ⟨w,h,fun _ _ => rfl⟩⟩

lemma trans (h : Stable P Q) (g : Stable Q R) : Stable P R := by
  refine ⟨h.1.trans g.1,fun w e => h.2.1 w (g.2.1 w e),?_⟩
  intro w e
  obtain ⟨v,hv,ev⟩ := h.2.2 w e
  obtain ⟨u,hu,eu⟩ := g.2.2 v hv
  exact ⟨u,hu,fun i hi => (eu i (h.1 hi)).trans (ev i hi)⟩

end Stable

lemma Model.agree {P : Plan B F} {w v : B → F} (h : P.Model w)
    (e : ∀ i ∈ P.used, v i = w i) : P.Model v := by
  intro i hi
  obtain ⟨hy,hz⟩ := P.closed i hi
  rw [e i hi,e _ hy,e _ hz]
  exact h i hi

def insertRow (P : Plan B F) (i : B) (r : Node B F)
    (hy : r.y ∈ insert i P.used) (hz : r.z ∈ insert i P.used) : Plan B F where
  used := insert i P.used
  row := Function.update P.row i r
  closed := by
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨hy,hz⟩
    · rw [Function.update_of_ne h]
      obtain ⟨hu,hv⟩ := P.closed j ((mem_insert.mp hj).resolve_left h)
      exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv⟩

lemma inserted_iff {P : Plan B F} {i : B} (hi : i ∉ P.used)
    {r : Node B F} {hy : r.y ∈ insert i P.used} {hz : r.z ∈ insert i P.used}
    (w : B → F) :
    (P.insertRow i r hy hz).Model w ↔
      P.Model w ∧ r.test.eval (w i) (w r.y) (w r.z) = 0 := by
  simp only [Model,insertRow,forall_mem_insert,Function.update_self]
  rw [and_comm]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne hn]

lemma inserted_stable {P : Plan B F} {i : B} (hi : i ∉ P.used)
    {r : Node B F} {hy : r.y ∈ insert i P.used} {hz : r.z ∈ insert i P.used}
    (ok : ∀ w : B → F, ∃ t, r.test.eval t (Function.update w i t r.y)
      (Function.update w i t r.z) = 0) : Stable P (P.insertRow i r hy hz) := by
  refine ⟨subset_insert _ _,fun w hw => ((inserted_iff hi w).mp hw).1,?_⟩
  intro w hw
  obtain ⟨t,ht⟩ := ok w
  have e : ∀ j ∈ P.used, Function.update w i t j = w j := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  refine ⟨Function.update w i t,(inserted_iff hi _).mpr ⟨hw.agree e,?_⟩,e⟩
  rw [Function.update_self]
  exact ht

omit [Field F] in
lemma spare [Fintype B] (P : Plan B F) (h : P.used.card < Fintype.card B) :
    ∃ i, i ∉ P.used := by
  rw [← card_univ] at h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,hi⟩

lemma append_const [Fintype B] (P : Plan B F) (b : Bool)
    (h : P.used.card < Fintype.card B) :
    ∃ (Q : Plan B F) (i : B), Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → w i = bit F b := by
  obtain ⟨i,hi⟩ := P.spare h
  let r : Node B F := ⟨i,i,Rule.constant F b⟩
  have hm : i ∈ insert i P.used := mem_insert_self _ _
  refine ⟨P.insertRow i r hm hm,i,inserted_stable hi ?_,card_insert_of_notMem hi,hm,?_⟩
  · intro w
    exact ⟨bit F b,(Rule.constant_iff _ _ _ _).mpr rfl⟩
  · intro w hw
    exact (Rule.constant_iff _ _ _ _).mp ((inserted_iff hi w).mp hw).2

lemma append_gate [Fintype B] (P : Plan B F) (op : Bool → Bool → Bool)
    (h : P.used.card < Fintype.card B) {u v : B} (hu : u ∈ P.used) (hv : v ∈ P.used) :
    ∃ (Q : Plan B F) (i : B), Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ b c, w u = bit F b → w v = bit F c → w i = bit F (op b c) := by
  obtain ⟨i,hi⟩ := P.spare h
  let r : Node B F := ⟨u,v,Rule.operation F op⟩
  have hu' : u ∈ insert i P.used := mem_insert_of_mem hu
  have hv' : v ∈ insert i P.used := mem_insert_of_mem hv
  refine ⟨P.insertRow i r hu' hv',i,inserted_stable hi ?_,
    card_insert_of_notMem hi,mem_insert_self _ _,?_⟩
  · intro w
    have eu : u ≠ i := fun e => hi (e ▸ hu)
    have ev : v ≠ i := fun e => hi (e ▸ hv)
    obtain ⟨t,ht⟩ := Rule.operation_exists op (w u) (w v)
    refine ⟨t,?_⟩
    change (Rule.operation F op).eval t (Function.update w i t u) (Function.update w i t v) = 0
    rw [Function.update_of_ne eu,Function.update_of_ne ev]
    exact ht
  · intro w hw b c eb ec
    apply (Rule.operation_iff op _ b c).mp
    rw [← eb,← ec]
    exact ((inserted_iff hi w).mp hw).2

end Plan
end MaximumTransversals.Scalar.Coset
end
end

-- CosetCircuit
section
/-
Compile Proximity.Circuit to one grid rule per newly allocated wire.
The total cost bound includes the input rows and the output requirement.
-/

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F I A B : Type} [Field F] {D : Finset F}

namespace Plan

/-- Extending an already computed prefix gives the share constructor
a reusable output address. Inputs may alias, as needed by renaming. -/
theorem compile [Fintype B] {p : (A → Bool) → Bool} {n : ℕ}
    (h : Proximity.Circuit A p n) (P : Plan B F) (e : A → B)
    (he : ∀ i, e i ∈ P.used) (room : n + P.used.card ≤ Fintype.card B) :
    ∃ (Q : Plan B F) (o : B), Stable P Q ∧ Q.used.card ≤ P.used.card+n ∧ o ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ x : A → Bool, (∀ i, w (e i) = bit F (x i)) → w o = bit F (p x) := by
  induction h generalizing P with
  | input i =>
    exact ⟨P,e i,Stable.refl _,by omega,he i,fun _ _ _ h => h i⟩
  | const b =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := P.append_const b (by omega)
    exact ⟨Q,o,hq,cq.le,ho,fun w hw _ _ => ok w hw⟩
  | gate op _ _ il ir =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := il P e he (by omega)
    obtain ⟨R,v,hr,cr,hv,ok₂⟩ := ir Q e (fun i => hq.1 (he i)) (by omega)
    obtain ⟨S,o,hs,cs,ho,ok⟩ := R.append_gate op (by omega) (hr.1 hu) hv
    refine ⟨S,o,(hq.trans hr).trans hs,by omega,ho,?_⟩
    intro w hw x hx
    have wr := hs.2.1 w hw
    exact ok w hw _ _ (ok₁ w (hr.2.1 w wr) x hx) (ok₂ w wr x hx)
  | rename f _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P (fun i => e (f i)) (fun i => he (f i)) room
    exact ⟨Q,o,hq,cq,ho,fun w hw x hx => ok w hw (fun i => x (f i)) (fun i => hx (f i))⟩
  | @share A f g m n _ _ ia ib =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := ia P e he (by omega)
    let e' := fun i : Option A => Option.elim i u e
    have he' : ∀ i, e' i ∈ Q.used := by
      rintro (_|i)
      · exact hu
      · exact hq.1 (he i)
    obtain ⟨R,o,hr,cr,ho,ok₂⟩ := ib Q e' he' (by omega)
    refine ⟨R,o,hq.trans hr,by omega,ho,?_⟩
    intro w hw x hx
    apply ok₂ w hw (fun i => Option.elim i (f x) x)
    rintro (_|i)
    · exact ok₁ w (hr.2.1 w hw) x hx
    · exact hx i
  | weaken _ _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P e he (by omega)
    exact ⟨Q,o,hq,by omega,ho,ok⟩

def inputs (F : Type) [Field F] [Fintype A] (e : A ↪ B) : Plan B F where
  used := univ.map e
  row := fun i => ⟨i,i,Rule.boolean F⟩
  closed := fun _ h => ⟨h,h⟩

lemma inputs_mem [Fintype A] (e : A ↪ B) (i : A) : e i ∈ (inputs F e).used :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

lemma inputs_iff [Fintype A] (e : A ↪ B) (w : B → F) :
    (inputs F e).Model w ↔ ∃ x : A → Bool, ∀ i, w (e i) = bit F (x i) := by
  constructor
  · intro h
    have hh : ∀ i, ∃ b, w (e i) = bit F b :=
      fun i => (Rule.boolean_iff _ _ _).mp (h _ (inputs_mem e i))
    exact ⟨fun i => (hh i).choose,fun i => (hh i).choose_spec⟩
  · rintro ⟨x,hx⟩ j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact (Rule.boolean_iff _ _ _).mpr ⟨x i,hx i⟩

/-- At just one triple per active row supply that row's equation.
Every other triple carries the zero polynomial. -/
def grid (P : Plan (Address I D) F) : Data I D :=
  fun c => let i := first c
           if i ∈ P.used ∧ second c = (P.row i).y ∧ third c = (P.row i).z then
             (P.row i).test
           else ⟨0,0,0,0,0,0⟩

lemma grid_iff (P : Plan (Address I D) F) (w : Address I D → F) :
    Satisfies P.grid w ↔ P.Model w := by
  constructor
  · intro h i hi
    let c : Address (Tr I) D := Sum.elim i (Sum.elim (P.row i).y (P.row i).z)
    have h₀ : i ∈ P.used ∧ second c = (P.row i).y ∧ third c = (P.row i).z := ⟨hi,rfl,rfl⟩
    have he := h c
    simp only [grid, show first c = i from rfl, ite_eq_left h₀] at he
    exact he
  · intro h c
    simp only [grid]
    split
    · rename_i h'
      rw [h'.2.1,h'.2.2]
      exact h _ h'.1
    · simp [Rule.eval]

lemma append_require {P : Plan B F} {o u : B} (ho : o ∈ P.used) (hu : u ∉ P.used) :
    ∃ Q : Plan B F, ∀ w, Q.Model w ↔ P.Model w ∧ w o = 1 := by
  let t : Node B F := ⟨o,o,Rule.require F⟩
  have ho' : o ∈ insert u P.used := mem_insert_of_mem ho
  refine ⟨P.insertRow u t ho' ho',?_⟩
  intro w
  exact (inserted_iff hu w).trans (and_congr_right (fun _ => Rule.require_iff _ _ _))

end Plan

/-- An injective input layout and a finite table of gate equations
implement the circuit, with one additional address forcing acceptance. -/
theorem encode [Fintype A] [Fintype I] {p : (A → Bool) → Bool} {n : ℕ}
    (h : Proximity.Circuit A p n)
    (room : n + Fintype.card A + 1 ≤ Fintype.card (Address I D)) :
    ∃ (inp : A ↪ Address I D) (C : Data I D),
      (∀ x, p x = true → ∃ w, Satisfies C w ∧ ∀ i, w (inp i) = bit F (x i)) ∧
      (∀ w, Satisfies C w → ∃ x, p x = true ∧ ∀ i, w (inp i) = bit F (x i)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Address I D) by omega)
  let P := Plan.inputs F e
  have hc : P.used.card = Fintype.card A := by simp [P,Plan.inputs]
  obtain ⟨Q,o,hq,cq,ho,ok⟩ := Plan.compile h P e (Plan.inputs_mem e) (by omega)
  obtain ⟨u,hu⟩ := Q.spare (by omega)
  obtain ⟨R,hR⟩ := Plan.append_require ho hu
  have he (w : Address I D → F) : Satisfies R.grid w ↔ Q.Model w ∧ w o = 1 :=
    (Plan.grid_iff R w).trans (hR w)
  refine ⟨e,R.grid,?_,?_⟩
  · intro x hx
    let v := Function.extend e (fun i => bit F (x i)) (fun _ => 0)
    have hv : ∀ i, v (e i) = bit F (x i) := e.injective.extend_apply _ _
    obtain ⟨w,hw,ew⟩ := hq.2.2 v ((Plan.inputs_iff e v).mpr ⟨x,hv⟩)
    have hwm : ∀ i, w (e i) = bit F (x i) :=
      fun i => (ew _ (Plan.inputs_mem e i)).trans (hv i)
    refine ⟨w,(he w).mpr ⟨hw,?_⟩,hwm⟩
    rw [ok w hw x hwm,hx]
    rfl
  · intro w hw
    obtain ⟨hw',h1⟩ := (he w).mp hw
    obtain ⟨x,hx⟩ := (Plan.inputs_iff e w).mp (hq.2.1 w hw')
    refine ⟨x,bit_injective F ?_,hx⟩
    rw [← ok w hw' x hx,h1]
    rfl

end MaximumTransversals.Scalar.Coset
end
end

-- TestExactNet
section
/-
One computation shared by a family of circuits. All gate equations are
fixed in every predicate. Only the requested output changes. No error
correcting code for the input word is needed.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A B C I : Type} [Field F] {D : Finset F} {S : ℕ}

private theorem network [Fintype B] {p : C → (A → Bool) → Bool}
    (circuit : ∀ c, MaximumTransversals.Proximity.Circuit A (p c) S)
    (P : Plan B F) (e : A → B) (he : ∀ i, e i ∈ P.used)
    (T : Finset C) (room : T.card*S + P.used.card ≤ Fintype.card B) :
    ∃ Q : Plan B F, P.Stable Q ∧ Q.used.card ≤ P.used.card+T.card*S ∧
      ∀ c ∈ T, ∃ o ∈ Q.used, ∀ w, Q.Model w → ∀ x : A → Bool,
        (∀ i, w (e i) = bit F (x i)) → w o = bit F (p c x) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨P,Plan.Stable.refl _,by simp,by simp⟩
  | @insert c T h ih =>
    rw [card_insert_of_notMem h,Nat.succ_mul] at room ⊢
    obtain ⟨Q,hq,count,ok⟩ := ih (by omega)
    obtain ⟨R,o,hr,cap,live,out⟩ :=
      Plan.compile (circuit c) Q e (fun i => hq.1 (he i)) (by omega)
    refine ⟨R,hq.trans hr,by omega,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact ⟨o,live,out⟩
    · obtain ⟨j,hj,hj'⟩ := ok z a
      exact ⟨j,hr.1 hj,fun w hw => hj' w (hr.2.1 w hw)⟩

/-- Assigning all wires at once proves honest acceptance for every
true output. Conversely, for any wire assignment one common input
explains all outputs whose equations hold. -/
theorem wire_grid [Fintype A] [Fintype C] [Fintype I] {p : C → (A → Bool) → Bool}
    (circuit : ∀ c, MaximumTransversals.Proximity.Circuit A (p c) S)
    (room : Fintype.card C*S + Fintype.card A + 1 ≤ Fintype.card (Address I D)) :
    ∃ H : C → Data I D,
      (∀ x, ∃ w, ∀ c, p c x = true → Satisfies (H c) w) ∧
      (∀ w, ∃ x, ∀ c, Satisfies (H c) w → p c x = true) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Address I D) by omega)
  let P := Plan.inputs F e
  have count : P.used.card = Fintype.card A := by simp [P,Plan.inputs]
  obtain ⟨Q,stable,space,good⟩ := network circuit P e (Plan.inputs_mem e) univ
    (by rw [card_univ]; omega)
  rw [card_univ] at space
  obtain ⟨u,free⟩ := Q.spare (by omega)
  choose out live value using fun c => good c (mem_univ _)
  choose R equation using fun c => Plan.append_require (live c) free
  let H : C → Data I D := fun c => (R c).grid
  have link (w : Address I D → F) (c : C) :
      Satisfies (H c) w ↔ Q.Model w ∧ w (out c) = 1 :=
    (Plan.grid_iff _ _).trans (equation c w)
  refine ⟨H,?_,?_⟩
  · intro x
    let v := Function.extend e (fun i => bit F (x i)) (fun _ => 0)
    have hv : ∀ i, v (e i) = bit F (x i) := e.injective.extend_apply _ _
    obtain ⟨w,hw,ew⟩ := stable.2.2 v ((Plan.inputs_iff e v).mpr ⟨x,hv⟩)
    have bits : ∀ i, w (e i) = bit F (x i) :=
      fun i => (ew _ (Plan.inputs_mem e i)).trans (hv i)
    refine ⟨w,fun c yes => (link w c).mpr ⟨hw,?_⟩⟩
    rw [value c w hw x bits,yes]
    rfl
  · intro w
    by_cases valid : Q.Model w
    · obtain ⟨x,bits⟩ := (Plan.inputs_iff e w).mp (stable.2.1 w valid)
      refine ⟨x,fun c pass => bit_injective F ?_⟩
      rw [← value c w valid x bits,((link w c).mp pass).2]
      rfl
    · exact ⟨fun _ => false, fun c pass => (valid ((link w c).mp pass).1).elim⟩

end ShortClauses.ExactLine
end
end
