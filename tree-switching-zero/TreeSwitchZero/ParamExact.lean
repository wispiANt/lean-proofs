module

public import TreeSwitchZero.ParamRegular

@[expose] public section


/-! Exact top forms in a fixed chart. Real parameter polynomials act
on both sides of the differential. This lets us telescope cleared
identities and compare two orders by cross multiplication. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

variable [Fintype J] [DecidableEq V] {e : J → V} {w : ι → Vector V}
  {M : Submodule ℝ (RatFun V)} {y z : MvPolynomial ι (RatFun V)}

def ExactTop (e : J → V) (w : ι → Vector V) [Fintype ι]
    (y : MvPolynomial ι (RatFun V)) : Prop :=
  ∃ x, rep ((upper e univ w).D x) = y

variable [Fintype ι]

lemma exact_zero : ExactTop e w 0 := ⟨0, by simp⟩

lemma ExactTop.add (hy : ExactTop e w y) (hz : ExactTop e w z) :
    ExactTop e w (y + z) := by
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨v,rfl⟩ := hz
  exact ⟨x + v, by rw [map_add,map_add]⟩

lemma ExactTop.sub (hy : ExactTop e w y) (hz : ExactTop e w z) :
    ExactTop e w (y - z) := by
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨v,rfl⟩ := hz
  exact ⟨x - v, by rw [map_sub,map_sub]⟩

lemma ExactTop.mul (hy : ExactTop e w y) (p : MvPolynomial ι ℝ) :
    ExactTop e w (extend p * y) := by
  obtain ⟨x,rfl⟩ := hy
  let q := rep.symm p
  refine ⟨(clear e univ w q).source x, ?_⟩
  rw [(clear e univ w q).commute]
  change rep (multiply q q.support ((upper e univ w).D x)) = _
  rw [rep_multiplier, rep_all]; simp [q]

open Substitution
variable [Fintype V] [DecidableEq ι] {a : ι → Pol V} {b : Pol V}

theorem exact_supported_zero (ha : ∀ i, a i ∈ Lin V ℝ)
    (hb : Generic (Lin V ℝ) univ a b) (chart : Chart e univ (twist a b))
    (d : RatFun V) (hd : d ≠ 0)
    (hn : ∀ t ∈ M, ∃ H ∈ numerators univ a, inc H = d * t)
    {g : RatFun V} (hg : g ≠ 0) (hy : Supported M y)
    (he : ExactTop e (twist a b) (C g * y)) : y = 0 := by
  choose H hm hh using fun k => hn _ (hy k)
  let K : Poly ι (Pol V) := Finsupp.onFinset y.support H (by
    intro k hk
    by_contra h
    apply inc_ne hk
    rw [hh,notMem_support_iff.mp h,mul_zero])
  obtain ⟨x,hx⟩ := he
  let v := rep.symm (C g * y)
  have h1 : rep ((upper e univ (twist a b)).D x) =
      extend (1 : MvPolynomial ι ℝ) * rep v := by
    simp [v,hx]
  have h2 (k) : inc (K k) = d / g * v k := by
    change inc (H k) = d / g * (C g * y).coeff k
    rw [hh, coeff_C_mul, ← mul_assoc, div_mul_cancel₀ _ hg]
  have hv := unique_numerator ha hb chart one_ne_zero v x h1 _ (div_ne_zero hd hg) K hm h2
  have hy' : C g * y = 0 := by simpa [v] using congrArg rep hv
  exact (mul_eq_zero.mp hy').resolve_left (by simpa using hg)

theorem order_compare (ha : ∀ i, a i ∈ Lin V ℝ)
    (hb : Generic (Lin V ℝ) univ a b) (chart : Chart e univ (twist a b))
    (d : RatFun V) (hd : d ≠ 0)
    (hn : ∀ t ∈ M, ∃ H ∈ numerators univ a, inc H = d * t)
    {g : RatFun V} (hg : g ≠ 0) (hy : Supported M y) (hz : Supported M z)
    {p q : MvPolynomial ι ℝ}
    (he : ExactTop e (twist a b) (extend p - C g * y))
    (hf : ExactTop e (twist a b) (extend q - C g * z)) :
    extend q * y = extend p * z := by
  apply sub_eq_zero.mp
  apply exact_supported_zero ha hb chart d hd hn hg ((hy.mul q).sub (hz.mul p))
  convert (hf.mul p).sub (he.mul q) using 1
  ring

theorem regular_exchange (ha : ∀ i, a i ∈ Lin V ℝ)
    (hb : Generic (Lin V ℝ) univ a b) (chart : Chart e univ (twist a b))
    (d : RatFun V) (hd : d ≠ 0)
    (hn : ∀ t ∈ M, ∃ H ∈ numerators univ a, inc H = d * t)
    {g : RatFun V} (hg : g ≠ 0) (pairs : List (ι × ι))
    (orders : ∀ order : List (ι × ι), order.Perm pairs →
      ∃ (ps : List (MvPolynomial ι ℝ)) (z : MvPolynomial ι (RatFun V)),
        ps.prod ≠ 0 ∧ Supported M z ∧ ExactTop e (twist a b) (extend ps.prod - C g * z) ∧
          ∀ p ∈ ps, Exchange.Possible order p) :
    ∃ (q Δ : MvPolynomial ι ℝ) (θ : MvPolynomial ι (RatFun V)),
      q ≠ 0 ∧ constantCoeff Δ ≠ 0 ∧ constantCoeff θ ∈ M ∧
      ExactTop e (twist a b) (extend q * (extend Δ - C g * θ)) := by
  obtain ⟨qs,y,hq,hy,he,_⟩ := orders pairs (.refl _)
  have hall (order) (perm : List.Perm order pairs) :
      ∃ (ps : List (MvPolynomial ι ℝ)) (z : MvPolynomial ι (RatFun V)),
        extend ps.prod * y = extend qs.prod * z ∧ ∀ p ∈ ps, Exchange.Possible order p := by
    obtain ⟨ps,z,_,hz,hf,hp⟩ := orders order perm
    exact ⟨ps,z,order_compare ha hb chart d hd hn hg hy hz he hf,hp⟩
  obtain ⟨Δ,θ,hΔ,hθ,eq⟩ := hy.regular pairs hq hall
  refine ⟨qs.prod,Δ,θ,hq,hΔ,hθ 0,?_⟩
  convert he.mul Δ using 1
  rw [mul_sub,mul_sub,mul_left_comm (extend qs.prod) (C g),← eq]
  ring

end
end TreeSwitchZero.Residue.Forms
