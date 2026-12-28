module

public import Joined.FrozenRankTestNest
public import Joined.FrozenTrialMidpoint
public import Joined.OrderSuffixPrefix
public import Joined.PrivateJointSurvival

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

open Classical in
/-- A greedy pair's two tails are bounded by the marginal tails at
any feasible midpoint split. Its back row is read from the fixed
end of the frozen aggregate, whose suffixes are nested under a
uniform relabelling of the full order. -/
theorem pair_greedy_midpoint_tail {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (z s : ℤ) (hs : s ∈ Icc (max (-(M : ℤ)) (z-L)) (min L (z+M)))
    (u v : Fin f.count) (upper : Bool) :
    let greedy (π : ChainOrders b) := greedyOrderCutoffSum
      (π.1.toEmbedding.trans (rankPairInside b hm))
      (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
      (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
      (fun j X => f.test v j X = true)
    let bit (q : Prop) := if @ite Prop (upper = true) (inferInstance) q (¬q) then (1 : ℝ) else 0
    (𝔼 π : ChainOrders b, bit (z ≤ greedy π)) ≤
      (𝔼 π : ChainOrders b, bit (s ≤ f.cutoff π u))+
      (𝔼 π : ChainOrders b, bit (z-s ≤ f.cutoff π v)) := by
  classical
  intro greedy bit
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min L (z+M)
  have hTests := hf.2.2 v
  rcases hTests with ⟨_,_,hK,_,hg,_,_,hL,_,hBottom,_,_⟩
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have hGps : -2*(M : ℤ) ≤ z ∧ z ≤ 2*L := by omega
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hk : k ≤ b.m := by dsimp [k]; omega
  have hl : l ≤ b.N := by dsimp [l]; omega
  let e := rankPairInside b hm
  let e' := rankPairOutside b hm
  obtain ⟨T,hT⟩ := order_suffix_to_prefix e k hk
  obtain ⟨U,hU⟩ := order_suffix_to_prefix e' l hl
  let re : Equiv.Perm (ChainOrders b) := T.prodCongr U
  have hBottom' (w : Fin f.count) (X : Row a.n) : f.test w (-(M : ℤ)) X = true := by
    have H := (hf.2.2 w).2.2.2.2.2.2.2.2.2.1 X
    by_contra hn
    simp [hn] at H
  have hFit (t : ℤ) (ht : t ∈ Icc lo hi) :
      ((b.K : ℤ)+t).toNat+((b.K : ℤ)+(z-t)).toNat = k ∧
      ((b.g : ℤ)-t).toNat+((b.g : ℤ)-(z-t)).toNat = l := by
    have H := frozen_split_lengths b.K b.g M L z t hK (by omega)
      (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    convert H using 2 <;> congr 1 <;> ring
  have hPoint (π : ChainOrders b) :
      bit (z ≤ greedy π) ≤ bit (s ≤ f.cutoff π u)+bit (z-s ≤ f.cutoff (re π) v) := by
    let e₀ := (Fin.castLEEmb hk).trans (π.1.toEmbedding.trans e)
    let e₁ := (Fin.castLEEmb hl).trans (π.2.toEmbedding.trans e')
    let P (j : ℤ) := f.test u j ((chainOfOrders π).row j) = true
    let Q (j : ℤ) := f.test v j ((chainOfOrders (re π)).row j) = true
    have hFront (t : ℤ) (ht : t ∈ Icc lo hi) :
        orderedSegment e₀ (Equiv.refl _) 0 ((b.K : ℤ)+t).toNat ∪
          orderedSegment e₁ (Equiv.refl _) 0 ((b.g : ℤ)-t).toNat = (chainOfOrders π).row t := by
      have h := hFit t ht
      rw [ordered_segment_frozen_prefix e π.1 0 _ hk (by omega),
        ordered_segment_frozen_prefix e' π.2 0 _ hl (by omega)]
      exact private_ordered_prefix_row b hm π t
    have hBack (t : ℤ) (ht : t ∈ Icc lo hi) :
        orderedSegment e₀ (Equiv.refl _) ((b.K : ℤ)+t).toNat ((b.K : ℤ)+z-t).toNat ∪
          orderedSegment e₁ (Equiv.refl _) ((b.g : ℤ)-t).toNat ((b.g : ℤ)-(z-t)).toNat =
          (chainOfOrders (re π)).row (z-t) := by
      have h := hFit t ht
      rw [show (b.K : ℤ)+z-t = (b.K : ℤ)+(z-t) by ring,
        ordered_segment_frozen_prefix e π.1 _ _ hk h.1.le,
        ordered_segment_frozen_prefix e' π.2 _ _ hl h.2.le,
        show ((b.K : ℤ)+t).toNat = k-((b.K : ℤ)+(z-t)).toNat by omega,
        show ((b.g : ℤ)-t).toNat = l-((b.g : ℤ)-(z-t)).toNat by omega,
        hT π.1 _ (by omega),hU π.2 _ (by omega)]
      exact private_ordered_prefix_row b hm (re π) (z-t)
    have hP (j t : ℤ) (hj : lo ≤ j) (hjt : j ≤ t) (ht : t ≤ hi) : P t → P j :=
      private_rank_test_nest f hf u π j t (by dsimp [lo] at hj; omega) hjt (by dsimp [hi] at ht; omega)
    have hQ (j t : ℤ) (hj : z-hi ≤ j) (hjt : j ≤ t) (ht : t ≤ z-lo) : Q t → Q j :=
      private_rank_test_nest f hf v (re π) j t (by dsimp [hi] at hj; omega) hjt (by dsimp [lo] at ht; omega)
    have hActual := frozen_pair_survival_on_orders (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans e')
      (fun j X => j = -(M : ℤ) ∨ f.test u j X = true) (fun j X => f.test v j X = true)
      z hGps.1 hGps.2 hK (by omega) hk hl (fun _ => Or.inl rfl) (hBottom' v)
      (by
        intro i j hi hij hj hj'
        simp only [orderedSegment,Equiv.refl_toEmbedding,Function.Embedding.refl_trans] at hj' ⊢
        have H := private_ordered_prefix_row b hm π
        simp only [orderedSegment] at H
        rw [H j] at hj'
        rw [H i]
        exact hj'.elim (fun he => Or.inl (by omega))
          (fun hp => Or.inr (private_rank_test_nest f hf u π i j hi hij hj hp)))
      (by
        intro s hs i j hi hij hj hj'
        simp only [orderedSegment,Equiv.refl_toEmbedding,Function.Embedding.refl_trans] at hj' ⊢
        exact private_ordered_segment_nest f hf hm hM hN v π s i j hs hi hij hj hj')
    let t := clippedCutoff (lo-1) hi P
    have hT' := clippedCutoff_bounds (lo-1) hi (by dsimp [lo,hi]; omega) P
    have hStopEq : (clippedCutoff (lo-1) hi (fun j =>
        j = -(M : ℤ) ∨ f.test u j
          (orderedSegment e₀ (Equiv.refl _) 0 ((b.K : ℤ)+j).toNat ∪
           orderedSegment e₁ (Equiv.refl _) 0 ((b.g : ℤ)-j).toNat) = true)) = t := by
      unfold t clippedCutoff
      congr 2
      ext j
      simp only [mem_filter]
      apply and_congr_right
      intro hj
      have hJ := mem_Ioc.mp hj
      rw [hFront j (mem_Icc.mpr ⟨by omega,hJ.2⟩)]
      exact or_iff_right_of_imp (fun he => by subst j; exact hBottom' u _)
    have hIff : (z ≤ greedy π) ↔ lo ≤ t ∧ Q (z-t) := by
      dsimp only at hActual
      simp only [sub_neg_eq_add] at hActual
      change (z ≤ greedy π) ↔ _ at hActual
      have hActual' : (z ≤ greedy π) ↔ lo ≤ t ∧
          (z-t ≤ -(M : ℤ) ∨ f.test v (z-t)
            (orderedSegment e₀ (Equiv.refl _) ((b.K : ℤ)+t).toNat ((b.K : ℤ)+z-t).toNat ∪
             orderedSegment e₁ (Equiv.refl _) ((b.g : ℤ)-t).toNat ((b.g : ℤ)-(z-t)).toNat) = true) := by
        let Y := clippedCutoff (lo-1) hi (fun j =>
          j = -(M : ℤ) ∨ f.test u j
            (orderedSegment e₀ (Equiv.refl _) 0 ((b.K : ℤ)+j).toNat ∪
             orderedSegment e₁ (Equiv.refl _) 0 ((b.g : ℤ)-j).toNat) = true)
        change (z ≤ greedy π) ↔ lo ≤ Y ∧
          (z-Y ≤ -(M : ℤ) ∨ f.test v (z-Y)
            (orderedSegment e₀ (Equiv.refl _) ((b.K : ℤ)+Y).toNat ((b.K : ℤ)+z-Y).toNat ∪
             orderedSegment e₁ (Equiv.refl _) ((b.g : ℤ)-Y).toNat ((b.g : ℤ)-(z-Y)).toNat) = true) at hActual
        have hY : Y = t := hStopEq
        rwa [hY] at hActual
      rw [hActual']
      apply and_congr_right
      intro ht
      rw [hBack t (mem_Icc.mpr ⟨ht,hT'.2⟩)]
      exact or_iff_right_of_imp (fun he => by
        have htHi : t ≤ hi := hT'.2
        dsimp [hi] at htHi
        have hEq : z-t = -(M : ℤ) := by omega
        rw [hEq]
        exact hBottom' v _)
    have hSurv₁ := private_cutoff_survival_at_clip f hf π u s (by omega)
    have hSurv₂ := private_cutoff_survival_at_clip f hf (re π) v (z-s) (by omega)
    have H := frozen_trial_midpoint_indicators lo hi z s P Q hs hP hQ
    change s ≤ f.cutoff π u ↔ P s at hSurv₁
    change z-s ≤ f.cutoff (re π) v ↔ Q (z-s) at hSurv₂
    simp only [hIff,hSurv₁,hSurv₂]
    by_cases hA : lo ≤ t ∧ Q (z-t) <;> by_cases hP' : P s <;> by_cases hQ' : Q (z-s)
    all_goals
      cases upper
      · simp only [t] at hA
        simpa [bit,t,hA,hP',hQ'] using H.2
      · simp only [t] at hA
        simpa [bit,t,hA,hP',hQ'] using H.1
  refine (expect_le_expect (fun π _ => hPoint π)).trans_eq ?_
  rw [expect_add_distrib]
  congr 1
  exact expect_equiv re (fun _ => by simp) (fun _ _ => rfl)

end WindowRanks
