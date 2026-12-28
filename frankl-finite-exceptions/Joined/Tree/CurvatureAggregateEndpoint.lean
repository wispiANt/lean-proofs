module

public import Joined.Tree.CurvatureDrift
public import Joined.Tree.CurvatureScoreStep

@[expose] public section

universe u v w

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α β Ω : Type*} [DecidableEq α] [DecidableEq β]

/-- A uniform block of changed labels has mean equal to its size times
the cell mean. Its variance is at most the size times the cell's
mean squared score. -/
theorem curvature_endpoint_block_moments {α : Type u} [DecidableEq α] (A : Finset α) (d : ℕ) (hd : d ≤ A.card)
    (c : α → ℝ) :
    let Q (X : Finset α) := ∑ x ∈ X, c x
    let μ := 𝔼 x ∈ A, c x
    (𝔼 X ∈ A.powersetCard d, Q X) = d*μ ∧
    (𝔼 X ∈ A.powersetCard d, (Q X)^2) ≤
      (d : ℝ)*(𝔼 x ∈ A, (c x)^2)+(d*μ)^2 := by
  intro Q μ
  have he : (𝔼 X ∈ A.powersetCard d, Q X) = d*μ := by
    change smean A d Q = _
    unfold Q μ
    rw [smean_linear hd,expect_eq_sum_div_card]
    ring
  refine ⟨he,?_⟩
  by_cases h : d = 0
  · simp [h,Q]
  by_cases ha : 1 < A.card
  · have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h₂ : 0 < (A.card : ℝ)-1 := by exact_mod_cast (show 0 < (A.card : ℤ)-1 by omega)
    have h₃ : (d : ℝ) ≤ A.card := by exact_mod_cast hd
    have hk := (conditional_slice_score_moments A d hd c).2
    have hμ : (∑ x ∈ A,c x)/(A.card : ℝ) = μ := (expect_eq_sum_div_card ..).symm
    rw [hμ] at hk
    change (𝔼 X ∈ A.powersetCard d, (Q X-(d : ℝ)*μ)^2) = _ at hk
    have hv : (𝔼 X ∈ A.powersetCard d, (Q X)^2) =
        (𝔼 X ∈ A.powersetCard d, (Q X-(d : ℝ)*μ)^2)+((d : ℝ)*μ)^2 := by
      simp_rw [show ∀ X, (Q X-(d : ℝ)*μ)^2 = (Q X)^2-(2*((d : ℝ)*μ))*Q X+((d : ℝ)*μ)^2 by intro; ring,
        expect_add_distrib,expect_sub_distrib,← mul_expect,he,expect_const (powersetCard_nonempty.mpr hd)]
      ring
    rw [hv,hk]
    have hs : ((d : ℝ)*(A.card-d)/(A.card*(A.card-1))) ≤ (d : ℝ)/A.card := by
      rw [mul_div_mul_comm]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one h₂).mpr (by linarith))
    have hn : 0 ≤ (d : ℝ)*(A.card-d)/(A.card*(A.card-1)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₃)) (by positivity)
    have hh := mul_le_mul_of_nonneg_right hs (sum_nonneg (s := A) (fun x _ => sq_nonneg (c x)))
    rw [expect_eq_sum_div_card]
    rw [mul_sub]
    have heq : (d : ℝ)/A.card*(∑ x ∈ A,c x^2) = (d : ℝ)*((∑ x ∈ A,c x^2)/A.card) := by ring
    rw [heq] at hh
    nlinarith only [hh,mul_nonneg hn (mul_nonneg (Nat.cast_nonneg A.card) (sq_nonneg μ))]
  · have heq : d = A.card := by omega
    subst d
    have ht : (∑ x ∈ A, c x) = (A.card : ℝ)*μ := by
      dsimp [μ]
      rw [expect_eq_sum_div_card]
      have hA : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [powersetCard_self,expect_singleton,show Q A = ∑ x ∈ A, c x from rfl,ht]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun x _ => sq_nonneg _))

/-- Move the smooth aggregate weight between two ranks in one
conditional draw of the changed blocks. The linear drift uses the
two cell means and the remainder uses the block variances. -/
theorem curvature_endpoint_weight_shift {α : Type u} {β : Type v} {Ω : Type w}
    [DecidableEq α] [DecidableEq β] (S : Finset Ω)
    (A : Ω → Finset α) (B : Ω → Finset β) (d : ℕ)
    (hA : ∀ o ∈ S, d ≤ (A o).card) (hB : ∀ o ∈ S, d ≤ (B o).card)
    (c : α → ℝ) (e : β → ℝ) (base W : Ω → ℝ)
    (h h' : ℝ → ℝ) (L C v s : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hW : ∀ o ∈ S, |W o| ≤ 1) (hLip : ∀ o ∈ S, |h' (base o)| ≤ L)
    (hTaylor : ∀ o ∈ S, ∀ y : ℝ,
      |h (base o+y)-h (base o)-h' (base o)*y| ≤ C*y^2)
    (hv : (𝔼 o ∈ S, ((𝔼 x ∈ A o, (c x)^2)+(𝔼 y ∈ B o, (e y)^2))) ≤ v)
    (hs : (𝔼 o ∈ S, ((𝔼 x ∈ A o, c x)^2+(𝔼 y ∈ B o, e y)^2)) ≤ s) :
    |𝔼 o ∈ S, W o*(𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d,
      (h (base o+(∑ x ∈ X, c x)-(∑ y ∈ Y, e y))-h (base o)))| ≤
        L*(d : ℝ)*Real.sqrt (2*s)+2*C*((d : ℝ)*v+(d : ℝ)^2*s) := by
  let u (o : Ω) := 𝔼 x ∈ A o, c x
  let v₁ (o : Ω) := 𝔼 y ∈ B o, e y
  let q (o : Ω) := (𝔼 x ∈ A o, (c x)^2)+(𝔼 y ∈ B o, (e y)^2)
  let G (o : Ω) (X : Finset α) (Y : Finset β) := (∑ x ∈ X,c x)-(∑ y ∈ Y,e y)
  let D (o : Ω) := 𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d, G o X Y
  let E (o : Ω) := 𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d, (G o X Y)^2
  have hD (o : Ω) (ho : o ∈ S) : D o = (d : ℝ)*(u o-v₁ o) := by
    dsimp only [D,G]
    simp only [expect_sub_distrib,expect_const (powersetCard_nonempty.mpr (hA o ho)),
      expect_const (powersetCard_nonempty.mpr (hB o ho)),(curvature_endpoint_block_moments (A o) d (hA o ho) c).1,
      (curvature_endpoint_block_moments (B o) d (hB o ho) e).1]
    dsimp only [u,v₁]
    ring
  have hE (o : Ω) (ho : o ∈ S) : E o ≤ 2*((d : ℝ)*q o+(d : ℝ)^2*((u o)^2+(v₁ o)^2)) := by
    have hx := (curvature_endpoint_block_moments (A o) d (hA o ho) c).2
    have hy := (curvature_endpoint_block_moments (B o) d (hB o ho) e).2
    calc
      _ ≤ 𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d,
          2*((∑ x ∈ X,c x)^2+(∑ y ∈ Y,e y)^2) := by
        refine expect_le_expect fun X _ => expect_le_expect fun Y _ => ?_
        dsimp only [G]
        nlinarith only [sq_nonneg ((∑ x ∈ X,c x)+(∑ y ∈ Y,e y))]
      _ = 2*((𝔼 X ∈ (A o).powersetCard d, (∑ x ∈ X,c x)^2)+
          (𝔼 Y ∈ (B o).powersetCard d, (∑ y ∈ Y,e y)^2)) := by
        simp only [← mul_expect,expect_add_distrib,expect_const (powersetCard_nonempty.mpr (hA o ho)),
          expect_const (powersetCard_nonempty.mpr (hB o ho))]
      _ ≤ _ := by
        dsimp only [u,v₁,q]
        nlinarith only [hx,hy]
  change (𝔼 o ∈ S, q o) ≤ v at hv
  change (𝔼 o ∈ S, ((u o)^2+(v₁ o)^2)) ≤ s at hs
  have hs' : (𝔼 o ∈ S, (u o-v₁ o)^2) ≤ 2*s := by
    refine (expect_le_expect (g := fun o => 2*((u o)^2+(v₁ o)^2)) fun o _ => ?_).trans ?_
    · nlinarith only [sq_nonneg (u o+v₁ o)]
    · rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hDmean : (𝔼 o ∈ S, |u o-v₁ o|) ≤ Real.sqrt (2*s) := by
    have hp := expect_mul_sq_le_sq_mul_sq S (fun o => |u o-v₁ o|) (fun _ => (1 : ℝ))
    by_cases hr : S.Nonempty
    · simp only [mul_one,one_pow,sq_abs,expect_const hr] at hp
      have hn : 0 ≤ (𝔼 o ∈ S, |u o-v₁ o|) := expect_nonneg fun _ _ => abs_nonneg _
      have hc : 0 ≤ 2*s :=
        (expect_nonneg (fun _ _ => sq_nonneg _) : 0 ≤ 𝔼 o ∈ S, (u o-v₁ o)^2).trans hs'
      exact (Real.le_sqrt hn hc).mpr (hp.trans hs')
    · simp [(not_nonempty_iff_eq_empty.mp hr)]
  have hr (o : Ω) (ho : o ∈ S) :
      |𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d,
        (h (base o+G o X Y)-h (base o))| ≤ L*((d : ℝ)*|u o-v₁ o|)+C*E o := by
    let J (X : Finset α) (Y : Finset β) := h (base o+G o X Y)-h (base o)-h' (base o)*G o X Y
    have hEq (X : Finset α) (Y : Finset β) :
        h (base o+G o X Y)-h (base o) = h' (base o)*G o X Y+J X Y := by dsimp [J]; ring
    have heq₀ : (𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d,
        (h (base o+G o X Y)-h (base o))) =
        h' (base o)*D o+(𝔼 X ∈ (A o).powersetCard d, 𝔼 Y ∈ (B o).powersetCard d, J X Y) := by
      rw [expect_congr rfl (fun X _ => expect_congr rfl (fun Y _ => hEq X Y))]
      simp only [D,expect_add_distrib,← mul_expect]
    rw [heq₀]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · change |h' (base o)*D o| ≤ _
      rw [hD o ho]
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
      exact mul_le_mul_of_nonneg_right (hLip o ho) (by positivity)
    · refine (abs_expect_le ..).trans ?_
      refine (expect_le_expect fun X _ => abs_expect_le ..).trans ?_
      refine (expect_le_expect fun X _ => expect_le_expect fun Y _ => hTaylor o ho _).trans_eq ?_
      simp only [← mul_expect,E]
  have heq (o : Ω) (X : Finset α) (Y : Finset β) :
      base o+(∑ x ∈ X,c x)-(∑ y ∈ Y,e y) = base o+G o X Y := by dsimp [G]; ring
  simp_rw [heq]
  refine (abs_expect_le ..).trans ?_
  calc
    _ ≤ (𝔼 o ∈ S, (L*((d : ℝ)*|u o-v₁ o|)+C*E o)) := by
      refine expect_le_expect fun o ho => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hW o ho)).trans (hr o ho)
    _ ≤ (𝔼 o ∈ S, (L*((d : ℝ)*|u o-v₁ o|)+C*(2*((d : ℝ)*q o+(d : ℝ)^2*((u o)^2+(v₁ o)^2))))) :=
      expect_le_expect fun o ho => add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hE o ho) hC)
    _ ≤ _ := by
      simp only [expect_add_distrib,← mul_expect]
      rw [← expect_add_distrib S (fun o => u o^2) (fun o => v₁ o^2)]
      have hh := add_le_add (mul_le_mul_of_nonneg_left hDmean (show 0 ≤ L*(d : ℝ) by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d))
          (mul_le_mul_of_nonneg_left hs (sq_nonneg (d : ℝ)))) (show 0 ≤ C*2 by positivity))
      linarith only [hh]

end WindowTree
