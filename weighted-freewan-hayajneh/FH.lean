module

public import FH.Dominance
public import FH.Singular

@[expose] public section

/-!
# Weighted Freewan–Hayajneh inequality

The family index type is finite and nonempty. The matrix index type is finite and is
required to be nonempty only for the seminorm theorem. The power of each positive
definite matrix is defined by the spectral theorem. The proof of `kyFan` uses
framed determinants, three-lines interpolation and two prefix comparisons.
`freewanHayajneh` then applies Ky Fan dominance to a unitarily invariant seminorm.
-/

noncomputable section
namespace FH
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Spectral real powers, used only on positive definite arguments. -/
def power (X : Sq n) (x : ℝ) : Sq n := by
  classical
  exact if h : X.IsHermitian then
    (h.eigenvectorUnitary : Sq n) * diagonal (fun i => ((h.eigenvalues i ^ x : ℝ) : ℂ)) *
      (h.eigenvectorUnitary : Sq n)ᴴ
  else 0

/-- Sum of the k greatest eigenvalues, equal to the Ky Fan k-norm on the
positive cone. The descending list is zero padded. -/
def eigenSum (k : ℕ) (X : Sq n) : ℝ := by
  classical
  exact if h : X.IsHermitian then pref k (desc h.eigenvalues) else 0

lemma power_eq (X : PD n) (x : ℝ) : power X.val x = X.pow x := by
  rw [power,dif_pos X.pos.1,X.formula]
  rfl

lemma eigenSum_eq (X : PD n) (k : ℕ) : eigenSum k X.val = ky X k := by
  rw [eigenSum,dif_pos X.pos.1]
  rfl

/-- The weighted geometric mean A^s #_t B^s, expanded before taking the r-th power. -/
def geometric (A B : Sq n) (s t : ℝ) :=
  power A (s/2) *
    power (power A (-(s/2)) * power B s * power A (-(s/2))) t *
    power A (s/2)

lemma geometric_eq (A B : PD n) (s t r : ℝ) :
    power (geometric A.val B.val s t) r = ((A.mean B s t).raise r).val := by
  rw [geometric,power_eq,power_eq,power_eq]
  change power (A.pow _ * power (A.innerFactor B s).val t * A.pow _) r = _
  rw [power_eq]
  exact power_eq (A.mean B s t) r

variable (A B : ι → Sq n) (s t r p : ℝ)

def lhs := ∑ i, power (geometric (A i) (B i) s t) r

def rhs :=
  let L := power (∑ i, A i) ((1-t)*(s*r*p)/2)
  power (L * power (∑ i, B i) (t*(s*r*p)) * L) (1/p)

omit [DecidableEq ι] in
lemma identify (X Y : ι → PD n) :
    lhs (fun i => (X i).val) (fun i => (Y i).val) s t r = (raisedSum (C X Y s t) r).val ∧
    rhs (fun i => (X i).val) (fun i => (Y i).val) s t r p =
      ((target X Y t (s*r*p)).raise (1/p)).val := by
  constructor
  · unfold lhs
    simp_rw [geometric_eq]
    rfl
  · unfold rhs
    change power (power (total X).val _ * power (total Y).val _ * power (total X).val _) _ = _
    rw [power_eq,power_eq]
    exact power_eq (target X Y t (s*r*p)) _

variable {s t r p}
variable (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : 1 ≤ r) (hp : 0 < p)
include hA hB hs ht hr hp

/-- Simultaneous Ky Fan inequalities, including both endpoint weights. -/
theorem freewanHayajneh_eigenSum (k : ℕ) (hk : k ≤ Fintype.card n) :
    eigenSum k (lhs A B s t r) ≤ eigenSum k (rhs A B s t r p) := by
  let X : ι → PD n := fun i => ⟨A i,hA i⟩
  let Y : ι → PD n := fun i => ⟨B i,hB i⟩
  obtain ⟨l,q⟩ := identify s t r p X Y
  change lhs A B s t r = _ at l
  change rhs A B s t r p = _ at q
  rw [l,q,eigenSum_eq,eigenSum_eq]
  exact kyFan X Y hs ht hr hp hk

/-- The singular-value formulation, with zero padding beyond the dimension. -/
theorem freewanHayajneh_kyFan (k : ℕ) :
    kyFanNorm k (lhs A B s t r) ≤ kyFanNorm k (rhs A B s t r p) := by
  let X : ι → PD n := fun i => ⟨A i,hA i⟩
  let Y : ι → PD n := fun i => ⟨B i,hB i⟩
  obtain ⟨l,q⟩ := identify s t r p X Y
  change lhs A B s t r = _ at l
  change rhs A B s t r p = _ at q
  rw [l,q,kyFanNorm_pd,kyFanNorm_pd]
  exact kyFan X Y hs ht hr hp (min_le_right _ _)

/-- Weighted Freewan–Hayajneh for every two-sided unitarily invariant norm.
Definiteness of the norm is unnecessary. -/
theorem freewanHayajneh [Nonempty n] (N : Seminorm ℂ (Sq n))
    (hN : ∀ U V : unitaryGroup n ℂ, ∀ X : Sq n, N (U.val * X * V.val) = N X) :
    N (lhs A B s t r) ≤ N (rhs A B s t r p) := by
  let X : ι → PD n := fun i => ⟨A i,hA i⟩
  let Y : ι → PD n := fun i => ⟨B i,hB i⟩
  obtain ⟨l,q⟩ := identify s t r p X Y
  change lhs A B s t r = _ at l
  change rhs A B s t r p = _ at q
  have g : Invariant (fun M => N M) := by
    refine ⟨apply_nonneg N,?_,map_add_le_add N,fun U V u v => hN ⟨U,u⟩ ⟨V,v⟩⟩
    intro c hc M
    rw [← Complex.coe_smul,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  rw [l,q]
  exact dominance g _ _ fun _ hk => kyFan X Y hs ht hr hp hk
end FH
