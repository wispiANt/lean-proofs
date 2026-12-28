module

public import Joined.HiddenConditionalFeasible
public import Joined.PairFieldHistoryDrift
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem pair_hidden_part_geometry (n k M : ℕ) (R : ℝ)
    (hK : 6*(M+1) ≤ k) (hn : 9*k ≤ n) (hR : R ≤ (k : ℝ)/6)
    (mode : HiddenFieldMode) (j : ℤ)
    (hj : |j| ≤ HiddenFieldMode.rec (motive := fun _ => ℤ) (2*(M : ℤ)) (M : ℤ) mode)
    (x : ℕ) (hX : |(x : ℝ)-k| ≤ R) :
    let d := (HiddenFieldMode.rec (motive := fun _ => ℤ) (2*(k : ℤ)) (k : ℤ) mode+j).toNat
    d ≤ n ∧ (k : ℝ)/2 ≤ d ∧
      HiddenFieldMode.rec (motive := fun _ => Prop)
        ((k : ℝ)/2 ≤ (d : ℝ)-x) ((k : ℝ)/2 ≤ (n : ℝ)-x-d) mode := by
  intro d
  have hk : (6 : ℝ)*((M : ℝ)+1) ≤ k := by exact_mod_cast hK
  have hN : (9 : ℝ)*k ≤ n := by exact_mod_cast hn
  have hXX := (abs_le.mp hX).2.trans hR
  cases mode with
  | contains =>
    change |j| ≤ 2*(M : ℤ) at hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp hj
    have hD : (d : ℤ) = 2*(k : ℤ)+j := by
      change (((2*(k : ℤ)+j).toNat : ℕ) : ℤ) = _
      exact Int.toNat_of_nonneg (by omega)
    have hD' : (d : ℝ) = 2*(k : ℝ)+(j : ℝ) := by exact_mod_cast hD
    have hj' : -(2*(M : ℝ)) ≤ (j : ℝ) := by exact_mod_cast h₁
    exact ⟨by omega,by linarith only [hk,hD',hj'],by
      change (k : ℝ)/2 ≤ (d : ℝ)-x
      linarith only [hk,hD',hj',hXX]⟩
  | avoids =>
    change |j| ≤ (M : ℤ) at hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp hj
    have hD : (d : ℤ) = (k : ℤ)+j := by
      change ((((k : ℤ)+j).toNat : ℕ) : ℤ) = _
      exact Int.toNat_of_nonneg (by omega)
    have hD' : (d : ℝ) = (k : ℝ)+(j : ℝ) := by exact_mod_cast hD
    have hj' : -(M : ℝ) ≤ (j : ℝ) := by exact_mod_cast h₁
    have hj'' : (j : ℝ) ≤ M := by exact_mod_cast h₂
    exact ⟨by omega,by linarith only [hk,hD',hj'],by
      change (k : ℝ)/2 ≤ (n : ℝ)-x-d
      linarith only [hk,hN,hD',hj'',hXX]⟩

/-- The pair projection's actual hidden populations have the corrected
inside and outside margins throughout its short observation rectangle. -/
theorem pair_rounding_hidden_geometry {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (c₁ R : ℝ) (hc : 0 < c₁)
    (hg : c₁*(b.K : ℝ) ≤ b.g) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (hRI : R ≤ (b.K : ℝ)/6) (hRO : R ≤ (b.g : ℝ)/6)
    (mode : HiddenFieldMode) (j : ℤ)
    (hj : |j| ≤ HiddenFieldMode.rec (motive := fun _ => ℤ) (2*(M : ℤ)) (M : ℤ) mode)
    (X : Row a.n) (hI : |(prefixCount b.m X : ℝ)-b.K| ≤ R)
    (hO : |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R) :
    let F := pairRankField f mode j
    let c := min 1 c₁/2
    c*(b.K : ℝ) ≤ F.insideSize ∧ c*(b.K : ℝ) ≤ F.outsideSize ∧
    (F.conditionalRows b X).Nonempty ∧
    HiddenFieldMode.rec (motive := fun _ => Prop)
      (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-prefixCount b.m X ∧
        c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
      (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-F.insideSize ∧
        c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-F.outsideSize) mode := by
  intro F c
  let x := prefixCount b.m X
  let y := X.card-prefixCount b.m X
  have hI' := pair_hidden_part_geometry b.m b.K M R hKM hKi hRI mode j hj x hI
  have hO' := pair_hidden_part_geometry b.N b.g M R hgM hgi hRO mode (-j)
    (by simpa only [abs_neg] using hj) y hO
  have hC : c ≤ 1/2 := div_le_div_of_nonneg_right (min_le_left 1 c₁) (by norm_num)
  have hC' : c*(b.K : ℝ) ≤ (b.g : ℝ)/2 := by
    have H := (mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (by positivity : 0 ≤ (b.K : ℝ))).trans hg
    unfold c
    linarith only [H]
  have hA : c*(b.K : ℝ) ≤ (b.K : ℝ)/2 := by
    have H := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (b.K : ℝ))
    linarith only [H]
  have hB : c*(b.g : ℝ) ≤ (b.g : ℝ)/2 := by
    have H := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (b.g : ℝ))
    linarith only [H]
  cases mode with
  | contains =>
    dsimp only [HiddenFieldMode.rec] at hI' hO'
    simp only [← sub_eq_add_neg] at hO'
    change F.insideSize ≤ b.m ∧ (b.K : ℝ)/2 ≤ (F.insideSize : ℝ) ∧ (b.K : ℝ)/2 ≤ (F.insideSize : ℝ)-x at hI'
    change F.outsideSize ≤ b.N ∧ (b.g : ℝ)/2 ≤ (F.outsideSize : ℝ) ∧ (b.g : ℝ)/2 ≤ (F.outsideSize : ℝ)-y at hO'
    have hFitI : x ≤ F.insideSize := by
      exact_mod_cast (show (x : ℝ) ≤ F.insideSize by linarith only [hI'.2.2,Nat.cast_nonneg (α := ℝ) b.K])
    have hFitO : y ≤ F.outsideSize := by
      exact_mod_cast (show (y : ℝ) ≤ F.outsideSize by linarith only [hO'.2.2,Nat.cast_nonneg (α := ℝ) b.g])
    exact ⟨hA.trans hI'.2.1,hC'.trans hO'.2.1,
      hidden_field_feasible b hm F X hI'.1 hO'.1 hFitI hFitO,
      hA.trans hI'.2.2,hB.trans hO'.2.2⟩
  | avoids =>
    dsimp only [HiddenFieldMode.rec] at hI' hO'
    simp only [← sub_eq_add_neg] at hO'
    change F.insideSize ≤ b.m ∧ (b.K : ℝ)/2 ≤ (F.insideSize : ℝ) ∧ (b.K : ℝ)/2 ≤ (b.m : ℝ)-x-F.insideSize at hI'
    change F.outsideSize ≤ b.N ∧ (b.g : ℝ)/2 ≤ (F.outsideSize : ℝ) ∧ (b.g : ℝ)/2 ≤ (b.N : ℝ)-y-F.outsideSize at hO'
    have hFitI : x+F.insideSize ≤ b.m := by
      exact_mod_cast (show (x : ℝ)+(F.insideSize : ℝ) ≤ b.m by
        linarith only [hI'.2.2,Nat.cast_nonneg (α := ℝ) b.K])
    have hFitO : y+F.outsideSize ≤ b.N := by
      exact_mod_cast (show (y : ℝ)+(F.outsideSize : ℝ) ≤ b.N by
        linarith only [hO'.2.2,Nat.cast_nonneg (α := ℝ) b.g])
    exact ⟨hA.trans hI'.2.1,hC'.trans hO'.2.1,
      hidden_field_feasible b hm F X hI'.1 hO'.1 hFitI hFitO,
      hA.trans hI'.2.2,hB.trans hO'.2.2⟩

end WindowRanks
