module

public import Joined.Tree.ActualDesignatedGroupMean
public import Joined.Tree.DesignatedAveragedVarying

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- Choose the first completed cap separately on each design's
realized free split, then average the mean and the risk. -/
theorem weighted_designated_first_group {Ω : Type*} {m N n r a b : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N n) (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n)
    (R : Ω → Fin a → Row n) (T : Ω → Fin b → Row n)
    (t : DesignatedClippedShape a) (s : DesignatedClippedShape b) (ht : t.fits r) (hs : s.fits r)
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y) (hD : Shifted A.family)
    (hfree : ∀ u ∈ S, Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (univ.biUnion (R u) ∪ univ.biUnion (T u)))
    (hdis : ∀ u ∈ S, Disjoint (univ.biUnion (R u)) (univ.biUnion (T u)))
    (hR' : ∀ u ∈ S, Pairwise (fun i j => Disjoint (R u i) (R u j)))
    (hT' : ∀ u ∈ S, Pairwise (fun i j => Disjoint (T u i) (T u j)))
    (hRt : ∀ u ∈ S, ∀ i, 4*(R u i).card ≤ A.g) (hTt : ∀ u ∈ S, ∀ i, 4*(T u i).card ≤ A.g)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hK : 0 < A.K) (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L < A.M)
    (hclip : (2*((a+b : ℕ) : ℤ)-1)*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let E u := A.withOrders (σ u) (τ u)
    let F u := Fin.append (R u) (T u)
    let repeats u := univ.biUnion (F u)
    ∃ cap : Ω → AdjacentRankCap,
      (∑ u ∈ S, w u*(∑ i, 𝔼 π, (designatedClippedCutoff (E u) (fun _ : Fin 1 => F u i) π : ℝ))) ≤
        (∑ u ∈ S, w u*designatedSignedMean (E u) (repeats u) (a+b) (cap u))+
          ((a+b : ℕ) : ℝ)^2*(230*(A.M : ℝ)^2/A.K)+
          2*(a+b)*A.M*(∑ u ∈ S, w u*designatedFailure (E u) (repeats u) (a+b)) ∧
      (∑ u ∈ S, w u*designatedRisk (E u) (repeats u) (a+b) (cap u) c h) ≤
        (1+c)*(((a+b : ℕ) : ℝ)*(A.M+A.L))^2 := by
  classical
  intro E F repeats
  have hcap (u : Ω) (hu : u ∈ S) := actual_designated_first_group_mean (E u) (R u) (T u) t s ht hs
    (hd u hu) (hsep u hu) hD (hfree u hu) (hdis u hu) (hR' u hu) (hT' u hu) (hRt u hu) (hTt u hu)
    ha hb hab hba hK hrows hLM hclip hMK hMg hI hO hrg c h hc hh
  let cap (u : Ω) := if hu : u ∈ S then Classical.choose (hcap u hu) else ⟨0,0,by norm_num⟩
  refine ⟨cap,?_,?_⟩
  · let M₀ := ((a+b : ℕ) : ℝ)^2*(230*(A.M : ℝ)^2/A.K)
    let B₀ : ℝ := 2*(a+b)*A.M
    let H u := designatedSignedMean (E u) (repeats u) (a+b) (cap u)
    let p u := designatedFailure (E u) (repeats u) (a+b)
    calc
      _ ≤ ∑ u ∈ S, w u*(H u+M₀+B₀*p u) := by
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw u hu)
        simpa only [H,p,M₀,B₀,E,F,repeats,CompletedOrderData.withOrders,cap,dite_eq_left hu] using (Classical.choose_spec (hcap u hu)).1
      _ = _ := by
        change (∑ u ∈ S, w u*(H u+M₀+B₀*p u)) =
          (∑ u ∈ S, w u*H u)+M₀+B₀*(∑ u ∈ S, w u*p u)
        simp only [mul_add,sum_add_distrib,mul_left_comm (w _) B₀,← sum_mul,hn,one_mul]
        rw [mul_sum]
  · let B := (1+c)*(((a+b : ℕ) : ℝ)*(A.M+A.L))^2
    calc
      _ ≤ ∑ u ∈ S, w u*B := by
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw u hu)
        simpa only [E,F,repeats,CompletedOrderData.withOrders,cap,dite_eq_left hu,B] using (Classical.choose_spec (hcap u hu)).2
      _ = _ := by rw [← sum_mul,hn,one_mul]

end WindowTree
