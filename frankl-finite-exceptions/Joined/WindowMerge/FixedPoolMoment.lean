module

public import Joined.WindowMerge.FixedPoolDensity

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge

noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The observed fixed-count pool density against the exponential
score law. Only scalar proxy moments enter the normalizer. -/
theorem fixed_pool_relative_moment {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (c : ℝ) (n : ℕ) (hn : n ≤ K)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/64) (hclip : ∀ i j, |c*(v i-v j)| ≤ u)
    (hk : K+Fintype.card I < Fintype.card α)
    (hn₂ : n ≤ Fintype.card α-(K+Fintype.card I))
    (τ t R b c₂ θ offset : ℝ) (q : ℕ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (ht : 0 < t) (ht' : t ≤ 1) (hq : (q:ℝ) < R) (hR : R ≤ 2/t) :
    let P := PoolPositions K I O ≃ α
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ Finset.range n, (1+c*poolSlot v j p)
    let mass (S : Finset α) := ∑ p : P, if referencePool p = S then w else 0
    let num (S : Finset α) := ∑ p : P, if referencePool p = S then w*f p else 0
    let k := K+Fintype.card I
    let l := Fintype.card α-k
    let m₀ := (n:ℝ)/k+(n:ℝ)/l
    let B (S : Finset α) := θ*(∑ i ∈ S, v i)-offset
    let T := (Finset.univ : Finset α).powersetCard k
    let L := 52*u*|c| *m₀+|c*m₀-θ|
    let d := (2/t)^2*L^2*k*((∑ i, (v i)^2)/l)
    let E := 2*b+((1-t)*b+t/2*(c₂+d))
    (2/t)*(2*L*τ) ≤ 1 →
    Real.exp (-b) ≤ (𝔼 S ∈ T, Real.exp (B S)) →
    (𝔼 S ∈ T, Real.exp (B S)) ≤ Real.exp b →
    (𝔼 S ∈ T, Real.exp (2*B S)) ≤ Real.exp c₂ →
    (𝔼 S ∈ T, |num S/mass S/Real.exp (B S)-1|^q) ≤
      2*(q.factorial:ℝ)*(R-q)⁻¹^q*Real.exp (d+R*E) := by
  intro P w f mass num k l m₀ B T L d E hθ hlo hup hsecond
  obtain ⟨_,hpos,hm⟩ := fixed_pool_density_slice (I := I) (O := O) v c n hn
    (fun i j => (hclip i j).trans_lt (by linarith))
  have hk' : k < (univ : Finset α).card := by simpa [k]
  have hL : 0 ≤ L := by unfold L m₀; positivity
  have hbound := slice_density_relative_power univ k hk' (fun S => num S/mass S) B v L τ t R b c₂ q
    hL hτ (fun i _ => hv i) ht ht' hq hR hθ (fun S hS => (hpos S hS).2) hm hlo hup hsecond
  simp only [Finset.card_univ] at hbound
  apply hbound
  intro i _ j _ S _ hi hj hsize
  by_cases hij : i = j
  · subst j
    simp
  have hs : (insert i S).card = k := by rw [card_insert_of_notMem hi,hsize]
  have ht₀ : (insert j S).card = (insert i S).card := by
    rw [card_insert_of_notMem hi,card_insert_of_notMem hj]
  have hc : ((insert i S)ᶜ).card = l := by rw [card_compl,hs]
  have he (x : α) : x ∈ insert j S ↔ Equiv.swap i j x ∈ insert i S := by
    by_cases hxi : x = i
    · subst x; simp [hi,hj,hij,Ne.symm hij]
    by_cases hxj : x = j
    · subst x; simp
    simp [Equiv.swap_apply_of_ne_of_ne hxi hxj,hxi,hxj]
  have hx := fixed_pool_log_exchange (I := I) (O := O) v c n hn u hu hu' hclip
    (insert i S) (insert j S) i j (mem_insert_self _ _)
    (by simp [Ne.symm hij,hj]) he hs ht₀ (by rw [hc]; exact hn₂)
  simp only [hc,hs,abs_mul] at hx
  let a := Real.log (num (insert i S)/mass (insert i S))
  let b' := Real.log (num (insert j S)/mass (insert j S))
  change |b'-a+c*(v i-v j)*m₀| ≤ 52*u*(|c| *|v i-v j|)*m₀ at hx
  change |a-B (insert i S)-(b'-B (insert j S))| ≤ L*|v i-v j|
  rw [show a-B (insert i S)-(b'-B (insert j S)) =
      -(b'-a+c*(v i-v j)*m₀)+(c*m₀-θ)*(v i-v j) by
    unfold B
    rw [sum_insert hi,sum_insert hj]
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul]
  exact (add_le_add_left hx _).trans_eq (by unfold L; ring)

end
end WindowMerge
