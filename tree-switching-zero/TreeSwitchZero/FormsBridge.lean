module

public import TreeSwitchZero.FormsTwist
public import TreeSwitchZero.FormsKoszul

@[expose] public section


/-! Bridge the finitely supported form coefficients of the degree descent
to ordinary multivariate polynomial arithmetic in the parameters.
The two highest symbols become the Koszul maps in these coordinates. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J M R ι V : Type} [AddCommGroup M] [CommRing R]

def rep : Poly ι R ≃+ MvPolynomial ι R := AddMonoidAlgebra.coeffAddEquiv.symm

def atIndex (i : J) : Poly ι (J → M) →+ Poly ι M :=
  lift (AddMonoidHom.mk' (fun f : J → M => f i) (by intros; rfl))

lemma index_inj {x y : Poly ι (J → M)} (h : ∀ i, atIndex i x = atIndex i y) : x = y := by
  ext b i
  exact DFunLike.congr_fun (h i) b

lemma index_onto [Fintype J] (x : J → Poly ι M) :
    ∃ y : Poly ι (J → M), ∀ i, atIndex i y = x i := by
  classical
  let s := univ.biUnion (fun i => (x i).support)
  refine ⟨Finsupp.onFinset s (fun a i => x i a) ?_, fun i => ?_⟩
  · intro a ha
    by_contra hn
    exact ha (funext fun i => Finsupp.notMem_support_iff.mp
      (fun hi => hn (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)))
  · ext b
    rfl

@[simp] lemma rep_single (a : ι →₀ ℕ) (r : R) :
    rep (Finsupp.single a r) = monomial a r := rfl

@[simp] lemma index_single (i : J) (a : ι →₀ ℕ) (x : J → M) :
    atIndex i (Finsupp.single a x) = Finsupp.single a (x i) := by
  rw [atIndex, lift_single]
  rfl

variable [DecidableEq V] [Fintype J] (e : J → V) (s : Finset ι) (w : ι → Vector V)

def symbol (i : J) : MvPolynomial ι (RatFun V) :=
  ∑ a ∈ s, monomial (Finsupp.single a 1) (w a (e i))

lemma rep_upper (x : Poly ι (Vec J V)) :
    rep ((upper e s w).w x) = ∑ i, symbol e s w i * rep (atIndex i x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b y x _ _ ih =>
    rw [map_add, map_add, ih]
    simp only [map_add, mul_add, sum_add_distrib]
    apply congrArg (· + _)
    change rep (wedge s (fun a => dot (w a ∘ e)) (Finsupp.single b y)) = _
    rw [wedge_single, map_sum]
    simp only [rep_single, index_single, symbol, sum_mul, monomial_mul_monomial,
      dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, map_sum]
    rw [sum_comm]
    simp only [add_comm b]

lemma rep_lower (x : Poly ι (Table J V)) (i : J) :
    rep (atIndex i ((lower e s w).w x)) =
      ∑ j, symbol e s w j * (rep (atIndex j (atIndex i x)) - rep (atIndex i (atIndex j x))) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b y x _ _ ih =>
    rw [map_add, map_add, map_add, ih]
    simp only [map_add, add_sub_add_comm, mul_add, sum_add_distrib]
    apply congrArg (· + _)
    change rep (atIndex i (wedge s (fun a => boundary (dot (w a ∘ e))) (Finsupp.single b y))) = _
    rw [wedge_single, map_sum, map_sum]
    simp only [rep_single, index_single, symbol, sum_mul, ← map_sub, monomial_mul_monomial,
      boundary, dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, map_sum]
    rw [sum_comm]
    simp only [add_comm b]

variable (c : Coordinates (symbol e s w))
include c

theorem exact_lower (x : Poly ι (Vec J V)) (hx : (upper e s w).w x = 0) :
    ∃ B, (lower e s w).w B = x := by
  obtain ⟨B, hb⟩ := c.syzygy univ (fun i => rep (atIndex i x))
    (by rw [← rep_upper, hx, map_zero])
  choose rows hrows using fun i => index_onto (fun j => rep.symm (B i j))
  obtain ⟨t, ht⟩ := index_onto rows
  refine ⟨t, index_inj fun i => rep.injective ?_⟩
  rw [rep_lower]
  simp only [ht, hrows, AddEquiv.apply_symm_apply]
  exact (hb i (mem_univ i)).symm

theorem exact_upper (y : Poly ι (RatFun V)) (hy : c.sub univ (rep y) = 0) :
    ∃ x, (upper e s w).w x = y := by
  obtain ⟨u,hu⟩ := c.kernel univ (rep y) hy
  obtain ⟨x,hx⟩ := index_onto (fun i => rep.symm (u i))
  refine ⟨x, rep.injective ?_⟩
  rw [rep_upper]
  simp only [hx, AddEquiv.apply_symm_apply]
  exact hu.symm

theorem kill_upper (x : Poly ι (Vec J V)) :
    c.sub univ (rep ((upper e s w).w x)) = 0 := by
  rw [rep_upper, map_sum]
  exact sum_eq_zero (fun i hi => by rw [map_mul, c.kill _ _ hi, zero_mul])

end
end TreeSwitchZero.Residue.Forms
