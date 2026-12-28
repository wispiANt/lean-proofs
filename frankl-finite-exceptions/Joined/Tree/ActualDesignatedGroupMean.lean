module

public import Joined.Tree.DesignatedClippedSubtree

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 950000 in
/-- The actual first completed cap retains the heterogeneous row
means with the clipped-tree error and its own repair charge. -/
theorem actual_designated_first_group_mean {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (R : Fin a → Row n) (S : Fin b → Row n)
    (t : DesignatedClippedShape a) (s : DesignatedClippedShape b) (ht : t.fits r) (hs : s.fits r)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hD : Shifted A.family)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R ∪ univ.biUnion S))
    (hdis : Disjoint (univ.biUnion R) (univ.biUnion S))
    (hR' : Pairwise (fun i j => Disjoint (R i) (R j))) (hS' : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hRt : ∀ i, 4*(R i).card ≤ A.g) (hSt : ∀ i, 4*(S i).card ≤ A.g)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hK : 0 < A.K) (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L < A.M)
    (hclip : (2*((a+b : ℕ) : ℤ)-1)*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let F := Fin.append R S
    let T := univ.biUnion F
    ∃ cap : AdjacentRankCap,
      (∑ i, 𝔼 π, (designatedClippedCutoff A (fun _ : Fin 1 => F i) π : ℝ)) ≤
        designatedSignedMean A T (a+b) cap+
          ((a+b : ℕ) : ℝ)^2*(230*(A.M : ℝ)^2/A.K)+2*(a+b)*A.M*designatedFailure A T (a+b) ∧
      designatedRisk A T (a+b) cap c h ≤ (1+c)*(((a+b : ℕ) : ℝ)*(A.M+A.L))^2 := by
  intro F T
  let e := (230*(A.M : ℝ)^2/A.K)
  have hcap {k : ℕ} (R : Fin k → Row n) (hc : ∀ i, 4*(R i).card ≤ A.g) :
      4*(univ.biUnion R).card ≤ k*A.g := by
    calc
      _ ≤ 4*∑ i, (R i).card := Nat.mul_le_mul_left _ (card_biUnion_le (s := univ) (t := R))
      _ = ∑ i, 4*(R i).card := mul_sum ..
      _ ≤ ∑ _ : Fin k, A.g := sum_le_sum fun i _ => hc i
      _ = _ := by simp
  have hF : T = univ.biUnion R ∪ univ.biUnion S := appended_recipient_sets R S
  have hfR := hfree.mono_right subset_union_left
  have hfS := hfree.mono_right subset_union_right
  have h₁ := designated_clipped_subtree_mean A hd hsep hD hK hLM.le hMK hMg hI hO hrg t ht R hfR hR' hRt
  have h₂ := designated_clipped_subtree_mean A hd hsep hD hK hLM.le hMK hMg hI hO hrg s hs S hfS hS' hSt
  have hm := actual_designated_clipped_mean A R S hd hsep hD hfR hfS ha hb hK hab hba
    hrows hLM.le hMK hMg hI hO hrg (hcap _ hRt) (hcap _ hSt)
  obtain ⟨cap,hmean,hvar⟩ := actual_designated_first_cap A R S hd hsep hD hfree hdis hR' hS'
    (fun i => by have := hRt i; omega) (fun i => by have := hSt i; omega) (by omega)
    hclip hrows hLM hMK hMg hI hO hrg (hcap _ hRt) (hcap _ hSt) c h hc hh
  refine ⟨cap,?_,by rwa [hF]⟩
  have he : 0 ≤ e := by positivity
  have hsq : ((a : ℝ)^2+(b : ℝ)^2+((a+b : ℕ) : ℝ))*e ≤ ((a+b : ℕ) : ℝ)^2*e := by
    apply mul_le_mul_of_nonneg_right _ he
    push_cast
    have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h₂ : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [hF,Fin.sum_univ_add]
  simp only [F,Fin.append_left,Fin.append_right]
  change _ ≤ _ + ((a+b : ℕ) : ℝ)^2*e + _
  change _ ≤ _ + (a : ℝ)^2*e at h₁
  change _ ≤ _ + (b : ℝ)^2*e at h₂
  change _ ≤ _ + ((a+b : ℕ) : ℝ)*e at hm
  linarith only [h₁,h₂,hm,hmean,hsq]

end WindowTree
