module

public import Joined.DesignationSquare
public import Joined.Mean.DesignRow
public import Joined.NodeDesignMarginals
public import Joined.PermutationVariance

@[expose] public section

/-! Second moments for the prescribed labels (33.1). A row receives a uniform part of each
group of slots, so its prescribed sum is controlled by the sums over the whole group. -/

open Finset Window WindowTree Window.Pairs WindowCompare
open scoped BigOperators Pointwise

namespace WindowMean

/-- The sum of `q` of `n` numbers in random order. -/
theorem subset_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (Y : Finset ι) :
    (𝔼 κ : Equiv.Perm ι, (∑ i ∈ Y, x (κ i))^2) ≤
      2*((Y.card:ℝ)/Fintype.card ι)^2*(∑ i, x i)^2 +
        4*((Y.card:ℝ)/Fintype.card ι)*∑ i, x i^2 := by
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hn | hn
  · haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hnR : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    set n : ℝ := (Fintype.card ι : ℝ)
    let u : ι → ℝ := fun i => if i ∈ Y then 1 else 0
    let α (i : ι) := u i - 𝔼 j, u j
    let β (i : ι) := x i - 𝔼 j, x j
    have hu : ∑ i, u i = Y.card := by simp [u]
    have hx : (𝔼 j, x j) = (∑ i, x i)/n := Fintype.expect_eq_sum_div_card _
    have hs (κ : Equiv.Perm ι) : ∑ i ∈ Y, x (κ i) = Y.card/n*(∑ i, x i) + permutationScore α β κ := by
      have h₁ : permutationScore α β κ = ∑ i, u i*β (κ i) := by
        have h₂ : ∑ i, β (κ i) = 0 := (Equiv.sum_comp κ β).trans (centered_coefficient_sum x)
        unfold permutationScore α
        simp only [sub_mul,sum_sub_distrib,← mul_sum,h₂,mul_zero,sub_zero]
      rw [h₁]
      simp only [β,mul_sub,sum_sub_distrib,← sum_mul,hu,hx]
      simp only [u,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]
      ring
    have hvar := permutation_score_second_moment α β (centered_coefficient_sum u)
      (centered_coefficient_sum x) hn
    have energy (y : ι → ℝ) : ∑ i, (y i - 𝔼 j, y j)^2 ≤ ∑ i, y i^2 := by
      have h₀ := centered_coefficient_sum y
      have : ∑ i, y i^2 = ∑ i, (y i - 𝔼 j, y j)^2 + 2*(𝔼 j, y j)*(∑ i, (y i - 𝔼 j, y j)) +
          n*(𝔼 j, y j)^2 := by
        rw [mul_sum,← sum_add_distrib,show n*(𝔼 j, y j)^2 = ∑ _i : ι, (𝔼 j, y j)^2 by
          rw [sum_const,card_univ,nsmul_eq_mul],← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this,h₀]
      have : 0 ≤ n*(𝔼 j, y j)^2 := by positivity
      linarith
    have hα : ∑ i, α i^2 ≤ Y.card := (energy u).trans (by simp [u])
    have hβ : ∑ i, β i^2 ≤ ∑ i, x i^2 := energy x
    have hv : (𝔼 κ : Equiv.Perm ι, permutationScore α β κ^2) ≤ 2*(Y.card/n)*∑ i, x i^2 := by
      rw [hvar]
      have h₁ : (∑ i, α i^2)*(∑ i, β i^2) ≤ Y.card*∑ i, x i^2 := by gcongr
      have h₀ : 0 ≤ (Y.card:ℝ)*∑ i, x i^2 := by positivity
      calc _ ≤ (Y.card*∑ i, x i^2)/(n/2) :=
            div_le_div₀ h₀ h₁ (by linarith) (by linarith)
        _ = _ := by field_simp
    calc _ ≤ 𝔼 κ : Equiv.Perm ι, (2*(Y.card/n*(∑ i, x i))^2 + 2*permutationScore α β κ^2) := by
          refine expect_le_expect fun κ _ => ?_
          rw [hs]
          nlinarith [sq_nonneg (Y.card/n*(∑ i, x i) - permutationScore α β κ)]
      _ = 2*(Y.card/n*(∑ i, x i))^2 + 2*𝔼 κ : Equiv.Perm ι, permutationScore α β κ^2 := by
          rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
      _ ≤ _ := by nlinarith
  · rcases Y.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
    · simp
    have hs : ∀ i, i = y := fun i => Fintype.card_le_one_iff.mp hn i y
    have : Unique ι := ⟨⟨y⟩,hs⟩
    have hY : Y = {y} := by ext i; simp [hs i,hy]
    have hc : Fintype.card ι = 1 := Fintype.card_unique
    have he : ∀ f : ι → ℝ, ∑ i, f i = f y := fun f => by
      rw [Fintype.sum_unique]; exact congrArg f (hs _)
    subst hY
    simp only [sum_singleton,card_singleton,hc,he]
    have : ∀ κ : Equiv.Perm ι, κ y = y := fun κ => hs _
    simp only [this,Fintype.expect_const]
    norm_num
    nlinarith [sq_nonneg (x y)]

/-- **A part of a group of slots.** The weight does not change when the group is reordered,
so the part `Y` of the group `E` is a uniform one. -/
theorem group_part {n : ℕ} (E Y : Row n) (hY : Y ⊆ E) (c : Fin n → ℝ)
    (G : Equiv.Perm (Fin n) → ℝ) (hG : ∀ ρ, 0 ≤ G ρ)
    (hinv : ∀ κ : Equiv.Perm (Fin n), (∀ x ∉ E, κ x = x) → ∀ ρ, G (ρ*κ) = G ρ) :
    (𝔼 ρ, G ρ*(∑ y ∈ Y, c (ρ y))^2) ≤
      𝔼 ρ, G ρ*(2*((Y.card:ℝ)/E.card)^2*(∑ x ∈ E, c (ρ x))^2 +
        4*((Y.card:ℝ)/E.card)*∑ x ∈ E, c (ρ x)^2) := by
  classical
  let e (κ : Equiv.Perm ↥E) : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype κ
  have he (κ : Equiv.Perm ↥E) (x : Fin n) (hx : x ∉ E) : e κ x = x :=
    Equiv.Perm.ofSubtype_apply_of_not_mem κ hx
  let Y' : Finset ↥E := univ.filter fun x => x.1 ∈ Y
  have hcard : Y'.card = Y.card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Y',mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply,
      Subtype.exists,exists_and_left,exists_prop]
    exact ⟨fun ⟨y,hy,_,h⟩ => h ▸ hy,fun h => ⟨x,h,hY h,rfl⟩⟩
  have hsum (f : Fin n → ℝ) : ∑ y ∈ Y, f y = ∑ y ∈ Y', f y.1 := by
    unfold Y'
    rw [sum_filter,sum_coe_sort E fun x => if x ∈ Y then f x else 0,← sum_filter]
    congr 1
    ext x; simp only [mem_filter]; exact ⟨fun h => ⟨hY h,h⟩,fun h => h.2⟩
  have hstep (κ : Equiv.Perm ↥E) : (𝔼 ρ, G ρ*(∑ y ∈ Y, c (ρ y))^2) =
      𝔼 ρ, G ρ*(∑ y ∈ Y', c (ρ (κ y).1))^2 := by
    refine (Fintype.expect_equiv (Equiv.mulRight (e κ)) _ _ fun ρ => ?_).symm
    change _ = G (ρ*e κ)*_
    rw [hinv (e κ) (he κ) ρ,hsum]
    congr 2
    refine sum_congr rfl fun y _ => ?_
    change _ = c (ρ (e κ y.1))
    rw [show e κ y.1 = (κ y).1 from Equiv.Perm.ofSubtype_apply_coe κ y]
  calc _ = 𝔼 κ : Equiv.Perm ↥E, 𝔼 ρ, G ρ*(∑ y ∈ Y', c (ρ (κ y).1))^2 := by
        rw [expect_congr rfl fun κ _ => (hstep κ).symm,Fintype.expect_const]
    _ = 𝔼 ρ, G ρ*𝔼 κ : Equiv.Perm ↥E, (∑ y ∈ Y', c (ρ (κ y).1))^2 := by
        rw [expect_comm]; simp only [mul_expect]
    _ ≤ _ := by
        refine expect_le_expect fun ρ _ => mul_le_mul_of_nonneg_left ?_ (hG ρ)
        have h := subset_sum_sq (fun x : ↥E => c (ρ x.1)) Y'
        rw [hcard,Fintype.card_coe,sum_coe_sort E fun x => c (ρ x),
          sum_coe_sort E fun x => c (ρ x)^2] at h
        exact h

/-- Second moment from two exponential moments. -/
theorem second_moment_of_exp {Ω : Type*} [Fintype Ω] (p X : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h₁ : ∑ x, p x = 1) (V : ℝ) (hu : ∑ x, p x*Real.exp (X x) ≤ Real.exp V)
    (hl : ∑ x, p x*Real.exp (-X x) ≤ Real.exp V) : ∑ x, p x*X x^2 ≤ 4*V^2+16 := by
  have key (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ 4*V^2+8*(Real.exp y*Real.exp (-V)) := by
    rcases le_total y (2*V) with h | h
    · have : y^2 ≤ (2*V)^2 := pow_le_pow_left₀ hy h 2
      have := mul_pos (Real.exp_pos y) (Real.exp_pos (-V))
      nlinarith
    · have h₂ := Real.quadratic_le_exp_of_nonneg (x := y/2) (by linarith)
      have h₃ : Real.exp (y/2) ≤ Real.exp y*Real.exp (-V) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      nlinarith [sq_nonneg V]
  have hpt (x) : X x^2 ≤ 4*V^2+8*Real.exp (-V)*(Real.exp (X x)+Real.exp (-X x)) := by
    have e₁ := mul_pos (Real.exp_pos (X x)) (Real.exp_pos (-V))
    have e₂ := mul_pos (Real.exp_pos (-X x)) (Real.exp_pos (-V))
    rcases le_total 0 (X x) with h | h
    · nlinarith [key _ h]
    · nlinarith [key (-X x) (by linarith)]
  have hc : Real.exp (-V)*Real.exp V = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ ∑ x, p x*(4*V^2+8*Real.exp (-V)*(Real.exp (X x)+Real.exp (-X x))) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hp x)
    _ = 4*V^2*(∑ x, p x)+8*Real.exp (-V)*((∑ x, p x*Real.exp (X x))+∑ x, p x*Real.exp (-X x)) := by
        rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ 4*V^2*1+8*Real.exp (-V)*(Real.exp V+Real.exp V) := by
        rw [h₁]
        gcongr
    _ = _ := by linear_combination 16*hc

end WindowMean
