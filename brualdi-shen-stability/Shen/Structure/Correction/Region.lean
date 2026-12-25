module

public import Shen.Structure.Correction.Span
public import Shen.Structure.Circulation.Transfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation
open scoped Classical
variable {r c k s d : ℕ} {A : Board r c} {γ : ℝ}

/-- Squares of G cut by at least c/D⁶ columns in the listed orientation. -/
def Common (A : Board r c) (cell : Fin r → Word s d) (D : ℕ) (q : Corner r) : Prop :=
  q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ Near (cell q.1) (cell q.2.2.1) ∧
    Near (cell q.2.1) (cell q.2.2.1) ∧ Near (cell q.2.1) (cell q.2.2.2) ∧
    Near (cell q.1) (cell q.2.2.2) ∧
    c ≤ D^6 * (univ.filter fun x => A q.1 x = 1 ∧ A q.2.1 x = 1 ∧ A q.2.2.1 x = -1 ∧
      A q.2.2.2 x = -1).card

theorem Common.flip {cell : Fin r → Word s d} {D : ℕ} (q : Corner r)
    (h : Common A cell D q) : Common A cell D (Crossing.flip q) := by
  obtain ⟨a,b,n1,n2,n3,n4,h⟩ := h
  refine ⟨a,b.symm,n4,n3,n2,n1,h.trans (le_of_eq ?_)⟩
  refine congrArg (fun s : Finset (Fin c) => D^6 * s.card) (filter_congr fun x _ => ?_)
  exact ⟨fun ⟨a,b,p,q⟩ => ⟨a,b,q,p⟩,fun ⟨a,b,p,q⟩ => ⟨a,b,q,p⟩⟩

abbrev rowNear (cell : Fin r → Word s d) (i j : Fin r) : Prop := Near (cell i) (cell j)

/-- Columns cutting some square of Y which is not common are few. -/
theorem bad_columns (cell : Fin r → Word s d) (D : ℕ) (Y : Finset (Fin r)) :
    D^6 * (univ.filter fun x => ¬GoodCol A (Common A cell D) (rowNear cell) Y x).card ≤
      Y.card^4 * c := by
  let I := (Y ×ˢ Y ×ˢ Y ×ˢ Y).filter fun q : Corner r => ¬(c ≤ D^6 *
    (univ.filter fun x => A q.1 x = 1 ∧ A q.2.1 x = 1 ∧ A q.2.2.1 x = -1 ∧ A q.2.2.2 x = -1).card)
  have sub : (univ.filter fun x => ¬GoodCol A (Common A cell D) (rowNear cell) Y x) ⊆
      I.biUnion fun q => univ.filter fun x => A q.1 x = 1 ∧ A q.2.1 x = 1 ∧ A q.2.2.1 x = -1 ∧
        A q.2.2.2 x = -1 := by
    intro x hx
    have hx := (mem_filter.mp hx).2
    unfold GoodCol at hx
    push Not at hx
    obtain ⟨i,hi,i',hi',j,hj,j',hj',e1,e2,n1,n2,n3,n4,a,b,p,q,h⟩ := hx
    refine mem_biUnion.mpr ⟨(i,i',j,j'),mem_filter.mpr ⟨by simp [hi,hi',hj,hj'],?_⟩,
      mem_filter.mpr ⟨mem_univ _,a,b,p,q⟩⟩
    exact fun k => h ⟨e1,e2,n1,n2,n3,n4,k⟩
  calc
    _ ≤ D^6 * ∑ q ∈ I, (univ.filter fun x => A q.1 x = 1 ∧ A q.2.1 x = 1 ∧ A q.2.2.1 x = -1 ∧
        A q.2.2.2 x = -1).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _q ∈ I, c := by
      rw [mul_sum]
      exact sum_le_sum fun q hq => (not_le.mp (mem_filter.mp hq).2).le
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (le_of_eq ?_))
      simp only [card_product]
      ring

/-- Cells of a loop of four words. -/
def region (cell : Fin r → Word s d) (q : Fin 4 → Word s d) : Finset (Fin r) :=
  univ.filter fun i => ∃ t, cell i = q t

theorem Cells.region_card (C : Cells A γ k s d) (q : Fin 4 → Word s d) :
    (region C.cell q).card ≤ 4*(k+1) := by
  have : region C.cell q ⊆ univ.biUnion fun t => cellOf C.cell (q t) := by
    intro i hi
    obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  refine ((card_le_card this).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun t _ => C.upper (q t)).trans ?_
  simp

/-- In every region of four cells an admissible robust triple survives and
every strong pair of rows is cut by an admissible column. -/
theorem Cells.region_cols (C : Cells A γ k s d) (hd : dense A γ) (hc : 0 < c)
    (hk : 1 ≤ k) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hk2 : 409600 < γ^2 * (k:ℝ)^2) {D : ℕ} (hD : k ≤ D)
    (q : Fin 4 → Word s d) :
    (∃ a b f, robust A γ a b f ∧
      GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) a ∧
      GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) b ∧
      GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) f) ∧
    ∀ i j, eta γ ≤ rho A i j →
      ∃ x, GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) x ∧ A i x ≠ A j x := by
  set Q := GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) with hQ
  set B := univ.filter fun x => ¬Q x with hB
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have small : (k:ℝ)^2 * B.card ≤ 4096 * c := by
    have h1 := bad_columns (A := A) C.cell D (region C.cell q)
    have h2 := C.region_card q
    have h3 : (region C.cell q).card ≤ 8*k := by omega
    have h4 : k^6 * B.card ≤ (8*k)^4 * c := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 6)).trans
      (h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 4)))
    have h5 : k^4 * (k^2 * B.card) ≤ k^4 * (4096 * c) := by
      calc
        _ = k^6 * B.card := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    exact_mod_cast Nat.le_of_mul_le_mul_left h5 (Nat.pow_pos hk)
  have hlt : 100 * (B.card:ℝ) < γ^2 * c := by
    by_contra hn
    have hn := not_lt.mp hn
    have h1 := mul_le_mul_of_nonneg_left hn (sq_nonneg (k:ℝ))
    have h2 := mul_lt_mul_of_pos_right hk2 hc'
    linarith
  constructor
  · by_contra hn
    push Not at hn
    have cover : robustTriples A γ ⊆ (B ×ˢ univ ×ˢ univ) ∪ ((univ ×ˢ B ×ˢ univ) ∪
        (univ ×ˢ univ ×ˢ B)) := by
      rintro ⟨x,y,z⟩ hp
      have hr : robust A γ x y z := (mem_filter.mp hp).2
      have := hn x y z hr
      simp only [mem_union,mem_product,mem_univ,true_and,and_true,hB,mem_filter]
      tauto
    have h1 := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    simp only [card_product,card_univ,Fintype.card_fin] at h1
    have h2 : ((robustTriples A γ).card:ℝ) ≤ 3 * B.card * (c:ℝ)^2 := by
      have : (robustTriples A γ).card ≤ 3 * B.card * c^2 := h1.trans (le_of_eq (by ring))
      exact_mod_cast this
    have h3 : γ * (c:ℝ)^3 ≤ 3 * B.card * (c:ℝ)^2 := hd.trans h2
    have h4 : (c:ℝ)^2 * (γ * c) ≤ (c:ℝ)^2 * (3 * B.card) := by linarith
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    have h6 : γ^2 * c ≤ γ * c := mul_le_mul_of_nonneg_right (by nlinarith) hc'.le
    have : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
    linarith
  · intro i j hij
    by_contra hn
    push Not at hn
    have h1 : (∑ x, mismatch A i j x) ≤ B.card := by
      have e : (B.card:ℝ) = ∑ x, if x ∈ B then (1:ℝ) else 0 := by simp
      rw [e]
      refine sum_le_sum fun x _ => ?_
      by_cases g : Q x
      · simp only [mismatch,hn x g,↓reduceIte]
        split <;> norm_num
      · have : x ∈ B := mem_filter.mpr ⟨mem_univ _,g⟩
        simp only [this,↓reduceIte,mismatch]
        split <;> norm_num
    unfold rho avg eta at hij
    rw [Fintype.card_fin,le_div_iff₀ hc'] at hij
    linarith

theorem Cells.covers (C : Cells A γ k s d) (hr : 0 < r) (hk : 1 ≤ k) (hγ : 0 < γ)
    (hsmall : 1/(d:ℝ)^25 ≤ γ/16) {Z : Finset (Fin r)} {U : Word s d}
    (hU : ∀ i, C.cell i = U → i ∈ Z) (x y z : Fin c) : Covers A γ Z x y z := by
  intro u v w _ _ _ h
  have := C.rich hr hk hsmall U h
  have pos : (0:ℝ) < k*γ/16 := by have : (0:ℝ) < k := by exact_mod_cast hk
                                  positivity
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast pos.trans_le this : 0 < _)
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
  exact ⟨i,hU i h1,h2⟩

theorem Cells.roots (C : Cells A γ k s d) (hA : Balanced A) (hr : 0 < r) (hk : 1 ≤ k)
    (hγ1 : γ ≤ 1) (hγ : 0 < γ) (hsmall : 1/(d:ℝ)^25 ≤ γ/16)
    (U : Word s d) (x : Fin c) {z : ℤ} (hz : IsSign z) :
    ∃ i, C.cell i = U ∧ A i x = z := by
  have h : γ/8 * r ≤ (pat A x x x z z z).card := by
    have h1 := half_col hA x hz
    have e : pat A x x x z z z = univ.filter fun i => A i x = z := by ext i; simp [pat]
    rw [e]
    have : (0:ℝ) < r := by exact_mod_cast hr
    nlinarith
  obtain ⟨i,hi,h1,_⟩ := C.covers hr hk hγ hsmall (Z := cellOf C.cell U) (U := U)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) x x x z z z hz hz hz h
  exact ⟨i,(mem_filter.mp hi).2,h1⟩

/-- Every cell has a row strongly separated from two prescribed rows. -/
theorem Cells.connector (C : Cells A γ k s d) (hA : Balanced A) (hr : 0 < r) (hc : 0 < c)
    (hk : 1 ≤ k) (hγ1 : γ ≤ 1) (hγ : 0 < γ) (hsmall : 1/(d:ℝ)^25 ≤ γ/16)
    (U : Word s d) (i p : Fin r) :
    ∃ v, C.cell v = U ∧ eta γ ≤ rho A i v ∧ eta γ ≤ rho A p v := by
  by_contra! hn
  have he : 0 < eta γ := by unfold eta; positivity
  have sub (v) (hv : C.cell v = U) :
      v ∈ ball A i (3 * eta γ) ∪ ball A p (2 * eta γ) := by
    rw [mem_union,mem_ball,mem_ball]
    by_cases h : eta γ ≤ rho A i v
    · right; linarith [hn v hv h]
    · left; linarith [not_le.mp h]
  have one (z : ℤ) (hz : IsSign z) : fraction (signed A C.cell U ⟨0,hc⟩ z)
      (ball A i (3 * eta γ) ∪ ball A p (2 * eta γ)) = 1 := by
    have e : signed A C.cell U ⟨0,hc⟩ z ∩ (ball A i (3 * eta γ) ∪ ball A p (2 * eta γ)) =
        signed A C.cell U ⟨0,hc⟩ z :=
      inter_eq_left.mpr fun v hv => sub v (mem_filter.mp hv).2.1
    obtain ⟨v,h1,h2⟩ := C.roots hA hr hk hγ1 hγ hsmall U ⟨0,hc⟩ hz
    have : 0 < (signed A C.cell U ⟨0,hc⟩ z).card :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h1,h2⟩⟩
    unfold fraction
    rw [e]
    exact div_self (by exact_mod_cast this.ne')
  have := C.two U U ⟨0,hc⟩ 1 i p (.inl rfl)
  dsimp only at this
  rw [one 1 (.inl rfl),one (-1) (.inr rfl)] at this
  have : 0 < γ^2 := by positivity
  linarith

end BrualdiShen.Crossing
