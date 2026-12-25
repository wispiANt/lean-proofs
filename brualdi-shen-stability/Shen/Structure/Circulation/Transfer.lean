module

public import Shen.Structure.Circulation.Duality
public import Shen.Structure.Circulation.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation
open scoped Classical
variable {r c k s d : ℕ} {A : Board r c} {γ : ℝ}

/-- Allowed matched pairs, positive row first. -/
def Allowed (A : Board r c) (cell : Fin r → Word s d) (x : Fin c) (i j : Fin r) : Prop :=
  A i x = 1 ∧ A j x = -1 ∧ Near (cell i) (cell j)

/-- Bounded edge flows with prescribed divergences and zero aggregate,
from the dual inequality on potentials. -/
theorem flow_of_dual (cell : Fin r → Word s d) (β : Fin c → Fin r → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (φ : Fin c → Fin r → ℝ) (g : Fin r → Fin r → ℝ), (∀ i j, g j i = -g i j) →
      ∑ x, ∑ i, β x i * φ x i ≤ B * ∑ x, ∑ i, ∑ j,
        if Allowed A cell x i j then |φ x i - φ x j - g i j| else 0) :
    ∃ y : Fin c → Fin r → Fin r → ℝ, (∀ x i j, |y x i j| ≤ B) ∧
      (∀ x i j, ¬Allowed A cell x i j → y x i j = 0) ∧
      (∀ x i, ∑ j, y x i j - ∑ j, y x j i = β x i) ∧
      ∀ i j, ∑ x, y x i j = ∑ x, y x j i := by
  let E := Fin c × Fin r × Fin r
  let K := (Fin c × Fin r) ⊕ (Fin r × Fin r)
  let al : E → Prop := fun e => Allowed A cell e.1 e.2.1 e.2.2
  let a : K → E → ℝ := fun k e => if al e then (match k with
    | .inl p => if p.1 = e.1 then (if p.2 = e.2.1 then 1 else 0) - (if p.2 = e.2.2 then 1 else 0)
        else 0
    | .inr p => (if p = e.2 then 1 else 0) - (if p = e.2.swap then 1 else 0)) else 0
  let b : K → ℝ := fun k => match k with
    | .inl p => β p.1 p.2
    | .inr _ => 0
  have dual (f : K → ℝ) (e : E) : ∑ k, a k e * f k =
      if al e then f (.inl (e.1,e.2.1)) - f (.inl (e.1,e.2.2)) -
        (f (.inr e.2.swap) - f (.inr e.2)) else 0 := by
    by_cases h : al e
    · simp only [a,h,↓reduceIte,K,Fintype.sum_sum_type,Fintype.sum_prod_type (f := fun p : Fin c × Fin r => _),
        sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ]
      rw [Finset.sum_eq_single e.1 (by intro x _ hx; simp [hx]) (by simp)]
      simp only [↓reduceIte,sum_sub_distrib,sum_ite_eq',mem_univ]
      ring
    · simp [a,h]
  obtain ⟨y,hy,hs⟩ := box_solution a b hB (by
    intro f
    have h1 := h (fun x i => f (.inl (x,i))) (fun i j => f (.inr (j,i)) - f (.inr (i,j)))
      (fun i j => by ring)
    have e1 : ∑ k, b k * f k = ∑ x, ∑ i, β x i * f (.inl (x,i)) := by
      simp [K,b,Fintype.sum_sum_type,Fintype.sum_prod_type]
    rw [e1]
    refine h1.trans (le_of_eq ?_)
    congr 1
    simp only [dual]
    simp only [E,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : Allowed A cell x i j
    · simp [al,h]
    · simp [al,h])
  let z : Fin c → Fin r → Fin r → ℝ := fun x i j => if Allowed A cell x i j then y (x,i,j) else 0
  refine ⟨z,fun x i j => ?_,fun x i j h => by simp [z,h],fun x i => ?_,fun i j => ?_⟩
  · by_cases h : Allowed A cell x i j
    · simp only [z,h,↓reduceIte]; exact hy _
    · simp only [z,h,↓reduceIte,abs_zero]; exact hB
  · have h1 := hs (.inl (x,i))
    rw [show b (.inl (x,i)) = β x i from rfl] at h1
    rw [← h1]
    simp only [E,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (by
      intro x' _ hx
      refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
      simp [a,Ne.symm hx]) (by simp)]
    have pt (p q : Fin r) : a (.inl (x,i)) (x,p,q) * y (x,p,q) =
        (if i = p then z x p q else 0) - (if i = q then z x p q else 0) := by
      by_cases h : Allowed A cell x p q
      · have ne : p ≠ q := by
          rintro rfl
          have := h.1.symm.trans h.2.1
          omega
        by_cases u : i = p <;> by_cases v : i = q <;> simp [a,al,z,h,u,v,ne,ne.symm]
      · simp [a,al,z,h]
    simp only [pt,sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp
    · simp
  · have h1 := hs (.inr (i,j))
    rw [show b (.inr (i,j)) = 0 from rfl] at h1
    rw [← sub_eq_zero,← sum_sub_distrib,← h1]
    simp only [E,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have pt (p q : Fin r) : a (.inr (i,j)) (x,p,q) * y (x,p,q) =
        (if i = p then (if j = q then z x p q else 0) else 0) -
          (if j = p then (if i = q then z x p q else 0) else 0) := by
      by_cases h : Allowed A cell x p q
      · have ne : p ≠ q := by
          rintro rfl
          have := h.1.symm.trans h.2.1
          omega
        by_cases u : i = p <;> by_cases v : j = q <;> by_cases u' : j = p <;>
          by_cases v' : i = q <;> simp [a,al,z,h,u,v,u',v',ne,ne.symm,Prod.ext_iff]
      · simp [a,al,z,h]
    simp only [pt,sum_sub_distrib]
    simp

/-- One robust reference triple has small total cost. -/
theorem cheap_triple (hd : dense A γ) (hγ : 0 < γ) (hc : 0 < c) (T : Fin c → ℝ)
    (hT : ∀ x, 0 ≤ T x) : ∃ a b f, robust A γ a b f ∧ γ * c * (T a + T b + T f) ≤ 3 * ∑ x, T x := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have pos : (0:ℝ) < (robustTriples A γ).card := lt_of_lt_of_le (by positivity) hd
  have ne : (robustTriples A γ).Nonempty := card_pos.mp (by exact_mod_cast pos)
  let f : Fin c × Fin c × Fin c → ℝ := fun p => T p.1 + T p.2.1 + T p.2.2
  have hf (p) : 0 ≤ f p := add_nonneg (add_nonneg (hT _) (hT _)) (hT _)
  obtain ⟨p,hp,hm⟩ := exists_min_image _ f ne
  refine ⟨p.1,p.2.1,p.2.2,(mem_filter.mp hp).2,?_⟩
  have h1 : (robustTriples A γ).card * f p ≤ ∑ q, f q := calc
    _ = ∑ _q ∈ robustTriples A γ, f p := by simp
    _ ≤ ∑ q ∈ robustTriples A γ, f q := sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => hf q
  have h2 : ∑ q, f q = 3 * (c:ℝ)^2 * ∑ x, T x := by
    simp only [f,Fintype.sum_prod_type,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,← mul_sum]
    ring
  have h3 := (mul_le_mul_of_nonneg_right hd (hf p)).trans h1
  rw [h2] at h3
  have h4 : (c:ℝ)^2 * (γ * c * f p) ≤ (c:ℝ)^2 * (3 * ∑ x, T x) := by linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- Every ordered edge cut by u appears once in each direction. -/
theorem allowed_total (hs : ∀ i x, IsSign (A i x)) (cell : Fin r → Word s d)
    {φ : Fin c → Fin r → ℝ} {g : Fin r → Fin r → ℝ} (hg : ∀ i j, g j i = -g i j) (u : Fin c) :
    ∑ l, incident A φ g cell u l =
      2 * ∑ i, ∑ j, if Allowed A cell u i j then |φ u i - φ u j - g i j| else 0 := by
  let P : Fin r → Fin r → ℝ := fun i j =>
    if Allowed A cell u i j then |φ u i - φ u j - g i j| else 0
  have pt (l i : Fin r) : (if Near (cell l) (cell i) then defect A φ g u i l else 0) =
      P i l + P l i := by
    have hsym : |φ u l - φ u i - g l i| = |φ u i - φ u l - g i l| := by
      rw [hg i l,← abs_neg]; congr 1; ring
    by_cases n : Near (cell l) (cell i)
    · have n' := n.symm
      rcases hs i u with p|p <;> rcases hs l u with q|q <;>
        simp [P,Allowed,defect,p,q,n,n',hsym]
    · have n' : ¬Near (cell i) (cell l) := fun h => n h.symm
      simp [P,Allowed,n,n']
  unfold incident around
  simp only [sum_filter,pt,sum_add_distrib]
  rw [sum_comm]
  change ∑ i, ∑ j, P i j + ∑ i, ∑ j, P i j = 2 * ∑ i, ∑ j, P i j
  ring

/-- Demand left by the constant weights 2/D. -/
def residue (A : Board r c) (cell : Fin r → Word s d) (D : ℕ) (x : Fin c) (i : Fin r) : ℝ :=
  A i x - (∑ j ∈ around cell (cell i), ((A i x : ℝ) - A j x)) / D

theorem demand_rows (hA : Balanced A) (cell : Fin r → Word s d) (D : ℕ) (i : Fin r) :
    ∑ x, residue A cell D x i = 0 := by
  have h (j) : ∑ x, (A j x : ℝ) = 0 := by exact_mod_cast hA.rows j
  have k : ∑ x, ∑ j ∈ around cell (cell i), ((A i x : ℝ) - A j x) = 0 := by
    rw [sum_comm]
    simp [sum_sub_distrib,h]
  simp only [residue]
  rw [sum_sub_distrib,← sum_div,k,h]
  simp

theorem demand_cols (hA : Balanced A) (cell : Fin r → Word s d) (D : ℕ) (x : Fin c) :
    ∑ i, residue A cell D x i = 0 := by
  have h : ∑ i, (A i x : ℝ) = 0 := by exact_mod_cast hA.cols x
  have : ∑ i, ∑ j, (if Near (cell i) (cell j) then ((A i x : ℝ) - A j x) else 0) = 0 := by
    have e : ∑ i, ∑ j, (if Near (cell i) (cell j) then ((A i x : ℝ) - A j x) else 0) =
        -∑ i, ∑ j, (if Near (cell i) (cell j) then ((A i x : ℝ) - A j x) else 0) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [near_comm]
      split <;> ring
    linarith
  simp only [residue,around,sum_filter]
  rw [sum_sub_distrib,← sum_div,this,h]
  simp

theorem half_col (hA : Balanced A) (x : Fin c) {z : ℤ} (hz : IsSign z) :
    2 * ((univ.filter fun i => A i x = z).card : ℝ) = r := by
  have h : ∑ i, (1 + z * A i x) = (r:ℤ) := by
    rw [sum_add_distrib,← mul_sum,hA.cols]; simp
  have h' : ∑ i, (1 + z * A i x) = 2 * ((univ.filter fun i => A i x = z).card : ℤ) := by
    rw [card_filter,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases hz with rfl|rfl <;> rcases hA.signs i x with p|p <;> simp [p]
  exact_mod_cast h'.symm.trans h

/-- Rows of a prescribed sign around a cell. -/
theorem Cells.sign_around (C : Cells A γ k s d) (hA : Balanced A) (hs : 0 < s) (hr : 0 < r)
    (U : Word s d) (x : Fin c) {z : ℤ} (hz : IsSign z) :
    |(((around C.cell U).filter fun j => A j x = z).card : ℝ) - (1 + s*(d-1) : ℕ) * (k/2)| ≤
      (1 + s*(d-1) : ℕ) * (k/(d:ℝ)^25) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have one (V : Word s d) :
      |(∑ i ∈ cellOf C.cell V, if A i x = z then (1:ℝ) else 0) - k/2| ≤ k/(d:ℝ)^25 := by
    have := C.pattern V x x x z z z
    simp only [and_self] at this
    have e : (k:ℝ)/r * (univ.filter fun i => A i x = z).card = k/2 := by
      have := half_col hA x hz
      field_simp
      linear_combination (k:ℝ) * this
    rw [e] at this
    convert this using 3
    rw [cellOf,← sum_filter,filter_filter]
    simp
  rw [card_filter]
  push_cast
  rw [sum_around C.cell U (fun i => if A i x = z then (1:ℝ) else 0)]
  have n := near_card hs U
  have e (t : ℝ) : ((1 + s*(d-1) : ℕ) : ℝ) * t = ∑ _V ∈ univ.filter (fun V => Near U V), t := by
    rw [sum_const,n,nsmul_eq_mul]
  have g := e (k/2)
  have g' := e (k/(d:ℝ)^25)
  push_cast at g g'
  rw [g,g',← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun V _ => one V)

theorem Cells.demand_eq (C : Cells A γ k s d) (hs' : ∀ i x, IsSign (A i x)) (D : ℕ) (x : Fin c)
    (i : Fin r) : residue A C.cell D x i =
      A i x * (1 - 2/D * ((around C.cell (C.cell i)).filter fun j => A j x = -A i x).card) := by
  have : ∑ j ∈ around C.cell (C.cell i), ((A i x : ℝ) - A j x) =
      A i x * (2 * ((around C.cell (C.cell i)).filter fun j => A j x = -A i x).card) := by
    rw [card_filter]
    push_cast
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rcases hs' i x with p|p <;> rcases hs' j x with q|q <;> norm_num [p,q]
  rw [residue,this]
  ring

theorem Cells.demand_bound (C : Cells A γ k s d) (hA : Balanced A) (hs : 0 < s) (hr : 0 < r)
    (hk : 1 ≤ k) (x : Fin c) (i : Fin r) :
    |residue A C.cell (k*(1 + s*(d-1))) x i| ≤ 2/(d:ℝ)^25 := by
  have neg : IsSign (-A i x) := by have := hA.signs i x; unfold IsSign at *; omega
  have h := C.sign_around hA hs hr (C.cell i) x neg
  have a1 : |(A i x : ℝ)| = 1 := by rcases hA.signs i x with p|p <;> norm_num [p]
  rw [C.demand_eq hA.signs,abs_mul,a1,one_mul]
  set N : ℝ := (((around C.cell (C.cell i)).filter fun j => A j x = -A i x).card : ℝ)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have L0 : (0:ℝ) < (1 + s*(d-1) : ℕ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  rw [Nat.cast_mul]
  set L : ℝ := ((1 + s*(d-1) : ℕ) : ℝ)
  have e : 1 - 2/(k*L)*N = -(2/(k*L)*(N - L*(k/2))) := by field_simp; ring
  rw [e,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2/(k*L))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The dual inequality at the scale needed for almost constant weights. -/
theorem Cells.dual (C : Cells A γ k s d) (hA : Balanced A) (hd : dense A γ)
    (hs : 0 < s) (d0 : 0 < d) (hr : 0 < r) (hc : 0 < c) (hk : 1 ≤ k)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hsmall : 1/(d:ℝ)^25 ≤ γ/16)
    (hnum : 40 * (42240 * 2^32) * ((1 + s*(d-1) : ℕ):ℝ)^3 * (d:ℝ)^10 ≤ γ^3 * (d:ℝ)^25)
    (φ : Fin c → Fin r → ℝ) (g : Fin r → Fin r → ℝ) (hg : ∀ i j, g j i = -g i j) :
    ∑ x, ∑ i, residue A C.cell (k*(1 + s*(d-1))) x i * φ x i ≤
      2/((k*(1 + s*(d-1)) : ℕ):ℝ)/(d:ℝ)^10 * ∑ x, ∑ i, ∑ j,
        if Allowed A C.cell x i j then |φ x i - φ x j - g i j| else 0 := by
  set β := residue A C.cell (k*(1 + s*(d-1)))
  let T : Fin c → ℝ := fun u => ∑ l, incident A φ g C.cell u l
  have T0 (u) : 0 ≤ T u := sum_nonneg fun l _ => sum_nonneg fun i _ => defect_nonneg _ _ _
  obtain ⟨a,b,f,rob,ht⟩ := cheap_triple hd hγ hc T T0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd' : (0:ℝ) < d := by exact_mod_cast d0
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have L0 : (0:ℝ) < (1 + s*(d-1) : ℕ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  rw [Nat.cast_mul]
  set L : ℝ := ((1 + s*(d-1) : ℕ) : ℝ) with hL
  set K₁ : ℝ := 42240 * 2^32
  let Z : ℝ := 5*(2/(d:ℝ)^25)*L*(K₁*L/(k*γ^2))
  have K0 : 0 < K₁ := by simp only [K₁]; norm_num
  have Z0 : 0 ≤ Z := by simp only [Z]; positivity
  have each (x : Fin c) : ∑ i, β x i * (φ x i - φ a i) ≤ Z * (T x + T a + T b + T f) := by
    choose h hh using fun U => C.local_gap (φ := φ) (g := g) hA hs hr hk hγ hγ1 hsmall hg
      (x := x) rob U
    refine (C.demand hs d0 hk (by positivity) (β x) (gap φ x a)
      (fun i => C.demand_bound hA hs hr hk x i) (demand_cols hA _ _ x) h).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun U _ => hh U) (by positivity)).trans ?_
    rw [← mul_sum,sum_cells C.cell (fun l => incident A φ g C.cell x l + incident A φ g C.cell a l +
          incident A φ g C.cell b l + incident A φ g C.cell f l)]
    simp only [sum_add_distrib]
    exact le_of_eq (by simp only [Z,T]; ring)
  have shift : ∑ x, ∑ i, β x i * φ x i = ∑ x, ∑ i, β x i * (φ x i - φ a i) := by
    simp only [mul_sub,sum_sub_distrib]
    have : ∑ x, ∑ i, β x i * φ a i = 0 := by
      rw [sum_comm]
      simp only [← sum_mul,β,demand_rows hA,zero_mul,sum_const_zero]
    rw [this,sub_zero]
  have total : ∑ x, T x = 2 * ∑ x, ∑ i, ∑ j,
      if Allowed A C.cell x i j then |φ x i - φ x j - g i j| else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => allowed_total hA.signs C.cell hg u
  set S := ∑ x, T x with hS
  have S0 : 0 ≤ S := sum_nonneg fun u _ => T0 u
  have anch : c * (T a + T b + T f) ≤ 3/γ * S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    linarith
  have sum4 : ∑ x, (T x + T a + T b + T f) ≤ 4/γ * S := by
    have e : ∑ x, (T x + T a + T b + T f) = S + c * (T a + T b + T f) := by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [e]
    have : S ≤ 1/γ * S := le_mul_of_one_le_left S0 ((one_le_div hγ).mpr hγ1)
    have h4 : 4/γ*S = 1/γ*S + 3/γ*S := by ring
    linarith
  rw [shift]
  calc
    _ ≤ ∑ x, Z * (T x + T a + T b + T f) := sum_le_sum fun x _ => each x
    _ ≤ Z * (4/γ * S) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left sum4 Z0
    _ = (40*K₁*L^3*(d:ℝ)^10) / (γ^3*(d:ℝ)^25) * (1/(k*L)/(d:ℝ)^10 * S) := by
      simp only [Z]; field_simp; ring
    _ ≤ 1 * (1/(k*L)/(d:ℝ)^10 * S) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_one (by positivity)]
      exact hnum
    _ = _ := by rw [total]; ring

/-- Exact fractional matchings from any sampled cell structure. -/
theorem Cells.weights (C : Cells A γ k s d) (hA : Balanced A) (hd : dense A γ)
    (hs : 0 < s) (d0 : 0 < d) (hr : 0 < r) (hc : 0 < c) (hk : 1 ≤ k)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hsmall : 1/(d:ℝ)^25 ≤ γ/16)
    (hnum : 40 * (42240 * 2^32) * ((1 + s*(d-1) : ℕ):ℝ)^3 * (d:ℝ)^10 ≤ γ^3 * (d:ℝ)^25) :
    Nonempty (Weights A C.cell (k*(1 + s*(d-1)))) := by
  set D := k*(1 + s*(d-1)) with hD
  obtain ⟨y,y1,y2,y3,y4⟩ := flow_of_dual (A := A) C.cell (residue A C.cell D)
    (B := 2/(D:ℝ)/(d:ℝ)^10) (by positivity)
    (C.dual hA hd hs d0 hr hc hk hγ hγ1 hsmall hnum)
  let e : Fin c → Fin r → Fin r → ℝ := fun x i j => if Allowed A C.cell x i j then 2/(D:ℝ) else 0
  have pos_row (x i) (h : A i x = 1) : ∑ j, e x i j = 1 - residue A C.cell D x i := by
    rw [C.demand_eq hA.signs,h]
    simp only [e,Allowed,h,true_and,Int.cast_one,one_mul]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : (univ.filter fun j => A j x = -1 ∧ Near (C.cell i) (C.cell j)) =
        (around C.cell (C.cell i)).filter fun j => A j x = -1 := by
      ext j; simp [around,and_comm]
    rw [this]; ring
  have neg_col (x j) (h : A j x = -1) : ∑ i, e x i j = 1 + residue A C.cell D x j := by
    rw [C.demand_eq hA.signs,h]
    simp only [e,Allowed,h,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : (univ.filter fun i => A i x = 1 ∧ Near (C.cell i) (C.cell j)) =
        (around C.cell (C.cell j)).filter fun i => A i x = 1 := by
      ext i; simp [around,near_comm (U := C.cell j),and_comm]
    rw [this]; push_cast; ring_nf
  have one_ne : (1:ℤ) ≠ -1 := by decide
  refine ⟨⟨fun x i j => e x i j + y x i j,?_,?_,?_,?_,?_⟩⟩
  · intro x i j h
    simp only [e,ite_eq_right (show ¬Allowed A C.cell x i j from h),y2 x i j h,add_zero]
  · intro x i j h1 h2 h3
    simp only [e,ite_eq_left (show Allowed A C.cell x i j from ⟨h1,h2,h3⟩),add_sub_cancel_left]
    exact y1 x i j
  · intro x i h
    have z : ∑ j, y x j i = 0 := sum_eq_zero fun j _ => y2 x j i fun q => one_ne (h.symm.trans q.2.1)
    have := y3 x i
    rw [z,sub_zero] at this
    rw [sum_add_distrib,pos_row x i h,this]; ring
  · intro x j h
    have z : ∑ i, y x j i = 0 := sum_eq_zero fun i _ => y2 x j i fun q => one_ne (q.1.symm.trans h)
    have := y3 x j
    rw [z,zero_sub] at this
    rw [sum_add_distrib,neg_col x j h]
    linarith
  · intro i j
    rw [sum_add_distrib,sum_add_distrib,y4 i j]
    congr 1
    by_cases n : Near (C.cell i) (C.cell j)
    · have bal : ∑ x, ((A i x : ℝ) - A j x) = 0 := by
        rw [sum_sub_distrib]
        have h (j) : ∑ x, (A j x : ℝ) = 0 := by exact_mod_cast hA.rows j
        rw [h,h,sub_zero]
      have pt (x) : e x i j - e x j i = 1/(D:ℝ) * ((A i x : ℝ) - A j x) := by
        rcases hA.signs i x with p|p <;> rcases hA.signs j x with q|q <;>
          simp [e,Allowed,p,q,n,n.symm] <;> ring
      rw [← sub_eq_zero,← sum_sub_distrib]
      simp only [pt,← mul_sum,bal,mul_zero]
    · have n' : ¬Near (C.cell j) (C.cell i) := fun h => n h.symm
      simp [e,Allowed,n,n']

end BrualdiShen.Crossing
