module

public import Joined.PairHiddenRankNormSum
public import Joined.PairHiddenTailBounds
public import Joined.PairProjectionWindow

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

/-- The actual hidden rank families have the deviation and cubic
budgets required in §24.5, directly from the private twelfth
moment. The frozen pair estimate uses the two midpoint tails. -/
theorem pair_hidden_twelfth_budget (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S : ℕ → ℝ) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hMom : BigO (fun i => (D.tests i).average (fun o u => |((D.tests i).cutoff o u : ℝ)|^12))
      (fun i => (S i)^12)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      let f := D.tests i
      (∑ j : PairFieldIndex (D.M i), (signedPairRankField f j).deviation b) ≤ C*S i ∧
      (∑ j : PairFieldIndex (D.M i), let G := signedPairRankField f j
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ)) ≤ C*S i := by
  classical
  obtain ⟨B,hB,hMom⟩ := hMom
  let C := 2*(4 : ℝ)^12*(max 1 B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨8*(1+2*C^(1/3 : ℝ)),by positivity,?_⟩
  filter_upwards [hS,hMom,hD.2.2.2.2,pair_window_room D c₁ hc hD 6,hD.2.1]
    with i hSi hi hf hRoom hPure
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  let P := f.average (fun o u => |(f.cutoff o u : ℝ)|^12)
  have hMom' : P ≤ B*(S i)^12 := (le_abs_self _).trans
    (by simpa only [P,f,abs_of_nonneg (pow_nonneg (zero_le_one.trans hSi) _)] using hi)
  obtain ⟨hm,_,_,hKi,hgi,hKM,hgM⟩ := hRoom
  change 9*b.K ≤ b.m at hKi
  change 9*b.g ≤ b.N at hgi
  change 6*(D.M i+1) ≤ b.K at hKM
  change 6*(D.M i+1) ≤ b.g at hgM
  have hM : 2*(b.K+D.M i) ≤ b.m := by omega
  have hN : 2*(b.g+D.M i) ≤ b.N := by omega
  have hKg : b.K+b.g = (D.s.params i).d := Nat.add_sub_of_le hPure.1
  refine pair_hidden_rank_norm_sum f hf (S i) C hSi hC.le ?_
  intro j
  cases j with
  | inl z =>
    dsimp only [Sum.elim_inl,signedPairRankField,pairContainingField]
    intro hZ
    have hz := mem_Ioc.mp z.property
    have hK : 0 ≤ 2*(b.K : ℤ)+z.val := by omega
    have hg : 0 ≤ 2*(b.g : ℤ)-z.val := by omega
    have hsize : (2*(b.K : ℤ)+z.val).toNat+(2*(b.g : ℤ)-z.val).toNat =
        (D.s.params i).d+(D.s.params i).d := by omega
    by_cases hzBig : 4 ≤ |z.val|
    · have H := pair_containing_hidden_tail f hf hm hM hN z.val hz.1.le hzBig hK hsize
      have hZ₀ : 0 < |(z.val : ℝ)| := (zero_lt_one.trans_le hSi).trans_le hZ
      change _ ≤ C*(S i/|(z.val : ℝ)|)^12
      refine H.trans ?_
      have hDen : 0 ≤ (|(z.val : ℝ)|/4)^12 := by positivity
      calc
        2*(P/(|(z.val : ℝ)|/4)^12) ≤ 2*((B*(S i)^12)/(|(z.val : ℝ)|/4)^12) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMom' hDen) (by norm_num)
        _ = (2*(4 : ℝ)^12*B)*(S i/|(z.val : ℝ)|)^12 := by
          rw [div_pow,div_pow]
          field_simp [hZ₀.ne'] <;> ring
        _ ≤ C*(S i/|(z.val : ℝ)|)^12 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold C
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    · have hPt (X : Row (D.s.params i).n) :
          |aggregateTrialPass f z.val X-(if z.val ≤ 0 then 1 else 0)| ≤ 1 := by
        have H := frozen_aggregate_trial_probability f hf z.val X
        by_cases h : z.val ≤ 0
        · simp only [if_pos h,abs_of_nonpos (sub_nonpos.mpr H.2)]
          linarith only [H.1]
        · simpa only [if_neg h,sub_zero,abs_of_nonneg H.1] using H.2
      have hZ₀ : 0 < |(z.val : ℝ)| := (zero_lt_one.trans_le hSi).trans_le hZ
      have hFour : |(z.val : ℝ)| ≤ 4 := by exact_mod_cast (lt_of_not_ge hzBig).le
      have hLower : (1/4 : ℝ) ≤ S i/|(z.val : ℝ)| := by
        exact (le_div_iff₀ hZ₀).mpr (by linarith only [hFour,hSi])
      have hBase : 1 ≤ C*(1/4 : ℝ)^12 := by
        dsimp [C]
        norm_num
        have H := le_max_left (1 : ℝ) B
        linarith
      refine le_trans ?_ (hBase.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hLower 12) hC.le))
      change (𝔼 X ∈ (pairContainingField f z.val).rows b,
        |aggregateTrialPass f z.val X-(if z.val ≤ 0 then 1 else 0)|) ≤ 1
      by_cases hR : ((pairContainingField f z.val).rows b).Nonempty
      · exact (expect_le_expect (fun X _ => hPt X)).trans_eq (expect_const hR _)
      · simp [not_nonempty_iff_eq_empty.mp hR]
  | inr z =>
    dsimp only [Sum.elim_inr,signedPairRankField]
    intro hZ
    have hz := mem_Ioc.mp z.property
    have hz₀ : z.val ≠ 0 := by intro he; simp [he] at hZ; linarith
    have hK : ((b.K : ℤ)+z.val).toNat ≤ b.m := by omega
    have hg : ((b.g : ℤ)-z.val).toNat ≤ b.N := by omega
    have H := pair_avoiding_hidden_tail f hf hm z.val hz.1.le hz₀ hK hg
    have hEq : ∀ X : Row (D.s.params i).n,
        |-private_rank_mean f z.val X-(-(if z.val ≤ 0 then 1 else 0) : ℝ)| =
          |private_rank_mean f z.val X-(if z.val ≤ 0 then 1 else 0)| := by
      intro X
      rw [neg_sub_neg,abs_sub_comm]
    simp only [hEq]
    refine H.trans ((div_le_div_of_nonneg_right hMom' (by positivity)).trans ?_)
    rw [mul_div_assoc,← div_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by positivity : 0 ≤ S i/|(z.val : ℝ)|) 12)
    have H := le_max_right (1 : ℝ) B
    have H' := le_max_left (1 : ℝ) B
    norm_num [C]
    linarith

end WindowRanks
