module

public import Joined.Tree.CentralRankRegression
public import Joined.Tree.DeletedRankProjectionOriginal

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

private theorem scaled_score_norm {α : Type*} (I : Finset α) (a : ℕ) (v : α → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (hv : (a : ℝ)/I.card*(∑ x ∈ I,(v x)^2) ≤ 1)
    (q : ℕ) (hq : (q : ℝ)*u^2 ≤ a) :
    (q : ℝ)/I.card*(∑ x ∈ I,(u*v x)^2) ≤ 1 := by
  simp only [mul_pow,← mul_sum]
  calc
    _ = ((q : ℝ)*u^2)/I.card*(∑ x ∈ I,(v x)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hq (Nat.cast_nonneg I.card))
      (sum_nonneg fun _ _ => sq_nonneg _)).trans hv

set_option maxHeartbeats 950000 in
/-- The sharp negative-rank test bound carries over to central
linear scores. The two conditional coefficients preserve the
original coefficient budgets on their own parts. -/
theorem actual_central_rank_linear_bound {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F)
    (hK : v.K ≤ a.d) (hg : 0 < v.g) (hr : 1000 ≤ a.r)
    (hlo : a.r*v.K ≤ v.m) (hhi : v.m ≤ 2*a.r*v.K)
    (j : ℕ) (hj : 1 ≤ j) (hjK : 2*j ≤ v.K) (hroom : 2*(v.g+j) ≤ v.N)
    (hsmall : 8000*v.reject F (j-1) ≤ 1) :
    let I := initialSegment a.n v.m
    let O := Iᶜ
    let A := I \ initialSegment a.n (a.r/500)
    let k := v.K-j
    let l := v.g+j
    let δ := (𝔼 XY ∈ I.powersetCard k ×ˢ O.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)-
      (𝔼 XY ∈ A.powersetCard k ×ˢ O.powersetCard l, if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0)
    let reject (X Y : Row a.n) := 𝔼 U ∈ X.powersetCard k,
      𝔼 V ∈ (O.powersetCard l).filter (Y ⊆ ·), if U∪V ∉ F then (1 : ℝ) else 0
    ∀ (c b : Fin a.n → ℝ), (∑ u ∈ I,c u) = 0 → (∑ u ∈ O,b u) = 0 →
      (v.K : ℝ)/I.card*(∑ u ∈ I,(c u)^2) ≤ 1 →
      (v.g : ℝ)/O.card*(∑ u ∈ O,(b u)^2) ≤ 1 →
    |𝔼 X ∈ I.powersetCard v.K, 𝔼 Y ∈ O.powersetCard v.g,
      reject X Y*((∑ u ∈ X,c u)+(∑ u ∈ Y,b u))| ≤
      2*Real.sqrt 20*(8000*v.reject F (j-1))^(5/8 : ℝ)+Real.sqrt (2*δ) := by
  intro I O A k l δ reject c b hc hb hcV hbV
  have hI : I.card = v.m := card_initialSegment hm
  have hO : O.card = v.N := by rw [show O = Iᶜ from rfl,card_compl,Fintype.card_fin,hI]; rfl
  have hK' : v.K < I.card := by
    rw [hI]
    exact lt_of_lt_of_le (by have h₁ := Nat.mul_le_mul_right v.K (show 2 ≤ a.r by omega); omega) hlo
  have hk : k ≤ v.K := Nat.sub_le ..
  have hl : l ≤ O.card := by rw [hO]; dsimp [l]; omega
  have hg' : v.g ≤ l := Nat.le_add_right ..
  have hp : 0 < l := by dsimp [l]; omega
  let ρ := ((I.card-v.K : ℕ) : ℝ)/((I.card-k : ℕ) : ℝ)
  let η := (v.g : ℝ)/l
  let f (X Y : Row a.n) := if X∪Y ∉ F then (1 : ℝ) else 0
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hρ' : ρ ≤ 1 := by
    have hd : (0 : ℝ) < ((I.card-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < I.card-k by omega)
    exact (div_le_one hd).mpr (by exact_mod_cast (show I.card-v.K ≤ I.card-k by omega))
  have hη' : η ≤ 1 := (div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hg')
  have hc' : (k : ℝ)*ρ^2 ≤ v.K :=
    (mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hρ hρ')).trans (by exact_mod_cast hk)
  have hb' : (l : ℝ)*η^2 ≤ v.g := by
    rw [show (l : ℝ)*η^2 = (v.g : ℝ)*η by
      have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      dsimp [η]
      field_simp]
    exact mul_le_of_le_one_right (Nat.cast_nonneg v.g) hη'
  have hscore := actual_original_rank_linear v hm F hF hshift hK hg hr hlo hhi j hj hjK hroom hsmall
    (fun x => ρ*c x) (fun x => η*b x)
    (by change ∑ x ∈ I, ρ*c x = 0; rw [← mul_sum,hc,mul_zero])
    (by change ∑ x ∈ O, η*b x = 0; rw [← mul_sum,hb,mul_zero])
    (scaled_score_norm I v.K c ρ hρ hcV k hc') (scaled_score_norm O v.g b η hη hbV l hb')
  have he := central_rank_score_regression I O k v.K v.g l hk hK' hg' hl hp c b hc f
  change |𝔼 X ∈ I.powersetCard v.K, 𝔼 Y ∈ O.powersetCard v.g,
    (𝔼 U ∈ X.powersetCard k, 𝔼 V ∈ (O.powersetCard l).filter (Y ⊆ ·), f U V)*
      ((∑ u ∈ X,c u)+(∑ u ∈ Y,b u))| ≤ _
  simp only [expect_mul,he]
  convert hscore using 1
  congr 1
  rw [expect_product]
  exact expect_congr rfl fun U _ => expect_congr rfl fun V _ => by
    simp only [f,← mul_sum,ite_mul,one_mul,zero_mul,ρ,η]

end WindowTree
