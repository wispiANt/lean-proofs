module

public import Joined.Tree.CappedMerger
public import Joined.Tree.OrderChains

@[expose] public section

open Finset Window

namespace WindowTree

variable {Ω : Type*}

/-- Encode a signed rank as a positive natural number whose bottom is one. -/
def encodeCutoff (lo z : ℤ) : ℕ := (z-lo).toNat + 1

private theorem encode_mono (lo : ℤ) : Monotone (encodeCutoff lo) := by
  intro s t h
  unfold encodeCutoff
  omega

/-- On each realized order, a certified greedy cutoff is dominated by the
parent cutoff. An uncertified cutoff is at or below the bad-pool offset.
It needs a bottom replacement only when the parent test fails there. The
cap is chosen from the law on all orders and uses a single independent coin. -/
theorem completed_chain_cap {n : ℕ} (S : Finset Ω) (μ : Ω → ℝ)
    (lo mid hi : ℤ) (hlo : lo < mid) (hhi : mid ≤ hi)
    (pool : Ω → ℤ → Row n) (test : Row n → Prop) [DecidablePred test]
    (greedy : Ω → ℤ) (hμ : ∀ x ∈ S, 0 ≤ μ x) (hnorm : ∑ x ∈ S, μ x = 1)
    (hclip : ∀ x ∈ S, greedy x ∈ Set.Icc lo hi)
    (hcert : ∀ x ∈ S, test (pool x (greedy x)) ∨ greedy x ≤ mid) :
    let X := fun x => encodeCutoff lo (lastPassing lo hi (fun z => test (pool x z)))
    let Y := fun x => if ¬test (pool x (greedy x)) ∧ ¬test (pool x mid) then 1
      else encodeCutoff lo (greedy x)
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let mean := (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
        θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ))
      mean = (∑ x ∈ S, μ x * Y x) ∧
      (∑ x ∈ S, μ x * (encodeCutoff lo (greedy x) : ℕ)) ≤ mean +
        ((encodeCutoff lo hi-1 : ℕ) : ℝ) * (∑ x ∈ S.filter (fun x => ¬test (pool x mid)), μ x) ∧
      ∀ f : ℕ → ℝ, Monotone (fun i => f (i+1)-f i) →
        (1-θ)*(∑ x ∈ S, μ x * f (min (X x) (cap+1))) +
          θ*(∑ x ∈ S, μ x * f (min (X x) (cap+2))) ≤ ∑ x ∈ S, μ x * f (Y x) := by
  intro X Y
  let good : Ω → ℤ → Prop := fun x z => test (pool x z)
  have dominates (x : Ω) (z : ℤ) (hz : z ∈ Set.Icc lo hi) (hp : good x z) :
      z ≤ lastPassing lo hi (good x) := by
    by_cases hl : z = lo
    · rw [hl]; exact (lastPassing_bounds (hlo.le.trans hhi) (good x)).1
    · unfold lastPassing
      apply le_max'
      refine mem_insert_of_mem ?_
      exact @mem_filter ℤ (good x) (fun z => Classical.propDecidable (good x z)) (Ioc lo hi) z |>.mpr
        ⟨mem_Ioc.mpr ⟨lt_of_le_of_ne hz.1 (Ne.symm hl),hz.2⟩,hp⟩
  apply capped_greedy_merge S μ X (fun x => encodeCutoff lo (greedy x))
    (encodeCutoff lo hi) (fun x => ¬test (pool x (greedy x))) (fun x => ¬test (pool x mid)) hμ hnorm
  · intro x hx
    exact ⟨by simp [X,encodeCutoff],
      encode_mono lo (lastPassing_bounds (hlo.le.trans hhi) (good x)).2⟩
  · intro x hx
    exact ⟨by simp [encodeCutoff], encode_mono lo (hclip x hx).2⟩
  · intro x hx h
    apply encode_mono
    classical
    rcases h with hp | hm
    · exact dominates x (greedy x) (hclip x hx) (not_not.mp hp)
    · rcases hcert x hx with hp | hz
      · exact dominates x (greedy x) (hclip x hx) hp
      · exact hz.trans (dominates x mid ⟨hlo.le,hhi⟩ (not_not.mp hm))


/-- Move the capped mean comparison back to the original signed ranks.
The greedy mean estimate is the exact local mean input from (24.2).
The repair costs only the probability of failure at the bad-pool
offset times the clip width accounted for by the encoding. -/
theorem signed_completed_merge_mean {n : ℕ} (S : Finset Ω) (μ : Ω → ℝ)
    (lo mid hi : ℤ) (hlo : lo < mid) (hhi : mid ≤ hi)
    (pool : Ω → ℤ → Row n) (test : Row n → Prop) [DecidablePred test]
    (greedy : Ω → ℤ) (hμ : ∀ x ∈ S, 0 ≤ μ x) (hnorm : ∑ x ∈ S, μ x = 1)
    (hclip : ∀ x ∈ S, greedy x ∈ Set.Icc lo hi)
    (hcert : ∀ x ∈ S, test (pool x (greedy x)) ∨ greedy x ≤ mid)
    (meanL meanR sL sR C K b : ℝ)
    (hmerge : |(∑ x ∈ S, μ x * (greedy x : ℝ)) - meanL - meanR| ≤ C*sL*sR/(b*K)) :
    let X := fun x => encodeCutoff lo (lastPassing lo hi (fun z => test (pool x z)))
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let t := (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
        θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ)) + (lo : ℝ)-1
      meanL + meanR ≤ t + C*sL*sR/(b*K) +
        ((encodeCutoff lo hi-1 : ℕ) : ℝ) * (∑ x ∈ S.filter (fun x => ¬test (pool x mid)), μ x) := by
  intro X
  obtain ⟨cap,θ,hθ,_,hcost,_⟩ := completed_chain_cap S μ lo mid hi hlo hhi pool test greedy
    hμ hnorm hclip hcert
  have he (x : Ω) (hx : x ∈ S) : (encodeCutoff lo (greedy x) : ℝ) = (greedy x : ℝ)-(lo : ℝ)+1 := by
    have h := (hclip x hx).1
    have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr h)
    unfold encodeCutoff
    exact_mod_cast congrArg (· + (1 : ℤ)) hcast
  have hsum : (∑ x ∈ S, μ x * (encodeCutoff lo (greedy x) : ℝ)) =
      (∑ x ∈ S, μ x * (greedy x : ℝ)) - (lo : ℝ)+1 := by
    simp only [sum_congr rfl (fun x hx => congrArg (μ x * ·) (he x hx)), mul_add, mul_sub,
      mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul, hnorm, one_mul]
  change (∑ x ∈ S, μ x * (encodeCutoff lo (greedy x) : ℝ)) ≤
    (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
      θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ)) +
      ((encodeCutoff lo hi-1 : ℕ) : ℝ) * (∑ x ∈ S.filter (fun x => ¬test (pool x mid)), μ x) at hcost
  rw [hsum] at hcost
  refine ⟨cap,θ,hθ,?_⟩
  have h := (neg_abs_le ((∑ x ∈ S, μ x * (greedy x : ℝ)) - meanL - meanR))
  linarith only [hmerge,h,hcost]


/-- A cap can be implemented by testing only at ranks below its value.
The capped chain has exactly the minimum of the original cutoff and
the cap. In particular a single common cap choice preserves nesting. -/
theorem lastPassing_intersect_cap (lo hi cap : ℤ) (hcap : lo ≤ cap)
    (pass : ℤ → Prop)
    (hnest : ∀ z t, lo < z → z ≤ t → t ≤ hi → pass t → pass z) :
    lastPassing lo hi (fun z => pass z ∧ z ≤ cap) = min (lastPassing lo hi pass) cap := by
  classical
  by_cases hhi : lo ≤ hi
  · let t := lastPassing lo hi pass
    let c := lastPassing lo hi (fun z => pass z ∧ z ≤ cap)
    have ht := lastPassing_bounds hhi pass
    have hc := lastPassing_bounds hhi (fun z => pass z ∧ z ≤ cap)
    have hnest' : ∀ z t, lo < z → z ≤ t → t ≤ hi →
      pass t ∧ t ≤ cap → pass z ∧ z ≤ cap :=
      fun z t hz hzt hth h => ⟨hnest z t hz hzt hth h.1,hzt.trans h.2⟩
    change c = min t cap
    apply le_antisymm
    · by_cases hlo : c = lo
      · exact hlo ▸ le_min ht.1 hcap
      · have hz : c ∈ Ioc lo hi := mem_Ioc.mpr ⟨lt_of_le_of_ne hc.1 (Ne.symm hlo),hc.2⟩
        have hp := (lastPassing_survival (fun z => pass z ∧ z ≤ cap) hz hnest').mp (le_refl c)
        exact le_min ((lastPassing_survival pass hz hnest).mpr hp.1) hp.2
    · let z := min t cap
      have hlo : lo ≤ z := le_min ht.1 hcap
      by_cases hz : z = lo
      · change z ≤ c
        rw [hz]
        exact hc.1
      · have hI : z ∈ Ioc lo hi := mem_Ioc.mpr
          ⟨lt_of_le_of_ne hlo (Ne.symm hz), (min_le_left _ _).trans ht.2⟩
        exact (lastPassing_survival (fun z => pass z ∧ z ≤ cap) hI hnest').mpr
          ⟨(lastPassing_survival pass hI hnest).mp (min_le_left _ _), min_le_right _ _⟩
  · have hEmpty : Ioc lo hi = ∅ := Ioc_eq_empty (fun h => hhi h.le)
    simp [lastPassing,hEmpty,min_eq_left hcap]

end WindowTree
