module

public import Joined.Tree.DesignatedAveragedTree
public import Joined.Tree.DesignatedLocalNode

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Only the free embeddings vary with the designation; ranks and
repair budgets are fixed across the experiment. -/
def CompletedOrderData.withOrders {m N n : ℕ} (A : CompletedOrderData m N n)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) : CompletedOrderData m N n :=
  { A with inside := σ, outside := τ }

/-- Compare conditional capped laws on their actual free embeddings
and then average the local mean and risk over the designations. -/
theorem designated_averaged_varying_orders {Ω : Type*} {m N n r a b : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N n) (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n)
    (hD : Shifted A.family) (hσ : ∀ u ∈ S, StrictMono (σ u)) (hτ : ∀ u ∈ S, StrictMono (τ u))
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y)
    (R T : Ω → Row n) (hRT : ∀ u ∈ S, Disjoint (R u) (T u))
    (hfree : ∀ u ∈ S, Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (R u∪T u))
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (hrg : 8 ≤ r*A.g) (hR : ∀ u ∈ S, 4*(R u).card ≤ a*A.g)
    (hT : ∀ u ∈ S, 4*(T u).card ≤ b*A.g) (hlarge : 8000 ≤ (a+b)*A.K)
    (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) (cap₁ cap₂ : Ω → AdjacentRankCap)
    (hsmall : let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
      let U := (((a+b : ℕ) : ℝ))*(2+(A.M : ℝ)+A.L)
      completedMergerPowerError C U h ≤ 1/100 ∧
        completedMergerPowerError C U 2 ≤ 1/10 ∧ completedMergerMeanError C h*U ≤ 1/100) :
    let E u := A.withOrders (σ u) (τ u)
    let c : ℝ := 1/260
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let v₁ (u : Ω) := designatedRisk (E u) (R u) a (cap₁ u) c h
    let v₂ (u : Ω) := designatedRisk (E u) (T u) b (cap₂ u) c h
    let p (u : Ω) := designatedFailure (E u) (R u∪T u) (a+b)
    ∃ cap : Ω → AdjacentRankCap,
      (∑ u ∈ S, w u*(designatedSignedMean (E u) (R u) a (cap₁ u)+designatedSignedMean (E u) (T u) b (cap₂ u))) ≤
        (∑ u ∈ S, w u*designatedSignedMean (E u) (R u∪T u) (a+b) (cap u)) +
          (completedMergerMeanError C h/(2*c))*(∑ u ∈ S, w u*(v₁ u+v₂ u)) +
            (2*(a+b)*A.M)*(∑ u ∈ S, w u*p u) ∧
      (∑ u ∈ S, w u*designatedRisk (E u) (R u∪T u) (a+b) (cap u) c h) ≤
        (3/2)*((∑ u ∈ S, w u*v₁ u)+(∑ u ∈ S, w u*v₂ u)) +
          120*(1+c)*((a+b : ℕ) : ℝ)^2*(A.M : ℝ)^2*(∑ u ∈ S, w u*p u)^(2/h : ℝ) := by
  classical
  intro Ex c C v₁ v₂ p
  let E := completedMergerMeanError C h
  have hE : 0 ≤ E := by dsimp only [E,completedMergerMeanError,C]; positivity
  have hc : 0 < c := by norm_num [c]
  have hp (u : Ω) : 0 ≤ p u := expect_nonneg fun _ _ => by split <;> norm_num
  have hVar (E : CompletedOrderData m N n) (R : Row n) (b : ℕ) (cap : AdjacentRankCap) (t : ℝ) :
      0 ≤ designatedCappedVariance E R b cap t := by
    unfold designatedCappedVariance
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap.normalized.2)
      (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg cap.normalized.1 (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  let s (u : Ω) := (designatedCappedVariance (Ex u) (R u) a (cap₁ u) h)^(1/h : ℝ)
  let t (u : Ω) := (designatedCappedVariance (Ex u) (T u) b (cap₂ u) h)^(1/h : ℝ)
  have hrisk (E : CompletedOrderData m N n) (V : Row n) (j : ℕ) (cap : AdjacentRankCap) :
      c*((designatedCappedVariance E V j cap h)^(1/h : ℝ))^2 ≤ designatedRisk E V j cap c h := by
    exact le_add_of_nonneg_left (hVar E V j cap 2)
  have hst (u : Ω) : E*s u*t u ≤ (E/(2*c))*(v₁ u+v₂ u) := by
    have h₁ : c*(s u)^2 ≤ v₁ u := hrisk (Ex u) (R u) a (cap₁ u)
    have h₂ : c*(t u)^2 ≤ v₂ u := hrisk (Ex u) (T u) b (cap₂ u)
    rw [mul_assoc E]
    have hh : s u*t u ≤ (v₁ u+v₂ u)/(2*c) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [h₁,h₂,mul_nonneg hc.le (sq_nonneg (s u-t u))]
    exact (mul_le_mul_of_nonneg_left hh hE).trans_eq (by ring)
  have localLaw (u : Ω) (hu : u ∈ S) := designated_local_node (Ex u) hD (hσ u hu) (hτ u hu) (hd u hu) (hsep u hu) (R u) (T u)
    (hRT u hu) (hfree u hu) ha hb hL hclip hab hba hrows hMK hMg hI hO hrg (hR u hu) (hT u hu) hlarge h hh hhp
    (cap₁ u) (cap₂ u) hsmall
  let cap (u : Ω) := if hu : u ∈ S then Classical.choose (localLaw u hu) else cap₁ u
  have hmean (u : Ω) (hu : u ∈ S) := (Classical.choose_spec (localLaw u hu)).1
  have hmoment (u : Ω) (hu : u ∈ S) := (Classical.choose_spec (localLaw u hu)).2
  refine ⟨cap,?_,?_⟩
  · calc
      _ ≤ ∑ u ∈ S, w u*(designatedSignedMean (Ex u) (R u∪T u) (a+b) (cap u) +
          (E/(2*c))*(v₁ u+v₂ u)+(2*(a+b)*A.M)*p u) := by
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw u hu)
        have hm := hmean u hu
        change _ ≤ _ + E*s u*t u + _ at hm
        rw [show cap u = Classical.choose (localLaw u hu) from dif_pos hu]
        exact hm.trans (add_le_add (add_le_add le_rfl (hst u)) le_rfl)
      _ = _ := by
        let B : ℝ := 2*(a+b)*A.M
        change (∑ u ∈ S, w u*(designatedSignedMean (Ex u) (R u∪T u) (a+b) (cap u) +
          (E/(2*c))*(v₁ u+v₂ u)+B*p u)) =
            (∑ u ∈ S, w u*designatedSignedMean (Ex u) (R u∪T u) (a+b) (cap u)) +
              (E/(2*c))*(∑ u ∈ S, w u*(v₁ u+v₂ u))+B*(∑ u ∈ S, w u*p u)
        simp only [mul_add,sum_add_distrib,← mul_sum,mul_left_comm _ (E/(2*c)),mul_left_comm _ B]
  · refine designated_averaged_energy S w p
      (fun u => designatedRisk (Ex u) (R u∪T u) (a+b) (cap u) c h) v₁ v₂ h hh (3/2)
      (120*(1+c)*((a+b : ℕ) : ℝ)^2*(A.M : ℝ)^2) (by positivity) hw hn (fun u _ => hp u) ?_
    intro u hu
    rw [show cap u = Classical.choose (localLaw u hu) from dif_pos hu]
    exact hmoment u hu

end WindowTree
