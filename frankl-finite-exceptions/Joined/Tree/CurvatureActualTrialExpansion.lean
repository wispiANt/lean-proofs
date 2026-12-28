module

public import Joined.FrozenFullFirstStopLoss
public import Joined.Tree.CurvatureTelescoping

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Integer form of the stopped-potential telescope. -/
theorem curvature_integer_clip_telescope (lo hi t : ℤ) (ht : t ∈ Icc lo hi)
    (h0 : (0 : ℤ) ∈ Icc lo hi) (G : ℤ → ℝ) :
    G t-G 0 =
      ∑ i ∈ Ioc lo hi, ((if i ≤ t then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0))*
        (G i-G (i-1)) := by
  have ht' := mem_Icc.mp ht
  have h0' := mem_Icc.mp h0
  let n := (hi-lo).toNat
  let T := (t-lo).toNat
  let C := (-lo).toNat
  let e : ℕ ↪ ℤ := ⟨fun j => lo+1+(j : ℤ),fun j k h => by
    change lo+1+(j : ℤ) = lo+1+(k : ℤ) at h
    omega⟩
  have he (j : ℕ) : e j = lo+1+(j : ℤ) := rfl
  have hm : (range n).map e = Ioc lo hi := by
    ext i
    simp only [mem_map,mem_range,mem_Ioc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      dsimp only [n] at hj
      rw [he]
      omega
    · intro h
      exact ⟨(i-lo-1).toNat,by dsimp only [n]; omega,by rw [he]; omega⟩
  have h := curvature_cutoff_telescope (show T ≤ n by dsimp [T,n]; omega)
    (show C ≤ n by dsimp [C,n]; omega) (fun j => G (lo+(j : ℤ)))
  have hT : lo+(T : ℤ) = t := by dsimp [T]; omega
  have hC : lo+(C : ℤ) = 0 := by dsimp [C]; omega
  simp only [hT,hC] at h
  rw [← hm,sum_map,h]
  refine sum_congr rfl fun j hj => ?_
  have hP : j < T ↔ e j ≤ t := by dsimp only [T]; rw [he]; omega
  have hQ : j < C ↔ e j ≤ 0 := by dsimp only [C]; rw [he]; omega
  rw [if_congr hP rfl rfl,if_congr hQ rfl rfl,he]
  rw [show lo+1+(j : ℤ)-1 = lo+(j : ℤ) by omega]
  rw [show lo+1+(j : ℤ) = lo+((j+1 : ℕ) : ℤ) by omega]

/-- The two single terms and the paired difference in the trial
expansion. The identity covers aggregate offsets outside the
individual clip, where their continued first test is deterministic. -/
theorem curvature_full_trial_expansion (M : ℕ) (z t : ℤ)
    (ht : t ∈ Icc (-(M : ℤ)) (M : ℤ)) (B : ℤ → ℝ) :
    let F (i : ℤ) := (if i ≤ t then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0)
    let G (i : ℤ) := B i-(if z ≤ i then 1 else 0)
    B t-(if z ≤ 0 then 1 else 0) = G 0+F z+
      ∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1)) := by
  intro F G
  let ref (i : ℤ) := if z ≤ i then (1 : ℝ) else 0
  have h0 : (0 : ℤ) ∈ Icc (-(M : ℤ)) (M : ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hB := curvature_integer_clip_telescope (-(M : ℤ)) (M : ℤ) t ht h0 B
  have hR : (∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(ref i-ref (i-1))) = F z := by
    rw [sum_eq_single z]
    · simp [ref,show ¬ z ≤ z-1 by omega]
    · intro i _ hi
      have he : z ≤ i ↔ z ≤ i-1 := by omega
      simp only [ref,he,sub_self,mul_zero]
    · intro hz
      have h : z ≤ -(M : ℤ) ∨ (M : ℤ) < z := by rw [mem_Ioc] at hz; omega
      obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
      have he : z ≤ t ↔ z ≤ 0 := by omega
      simp only [F,he,sub_self,zero_mul]
  have hAdd : (∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(B i-B (i-1))) =
      (∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1)))+
        (∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(ref i-ref (i-1))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp only [G,ref]; ring
  change B t-B 0 = _ at hB
  rw [hAdd,hR] at hB
  change B t-ref 0 = G 0+F z+_
  dsimp only [G]
  change B t-ref 0 = B 0-ref 0+F z+_
  linarith only [hB]

/-- The exact centered expansion on a frozen ordered aggregate.
The feasible clipped trial bit equals the full-stop bit before
expansion, so the bottom sentinel contributes the intended terms. -/
theorem curvature_actual_frozen_trial_expansion {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hHi : L ≤ (M : ℤ)) (z : ℤ) (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V))) (u v : Fin f.count) :
    let A := rankPairRow b hm (U,V)
    let t := aggregateFullFirstStopRank f A (o,u)
    let F (i : ℤ) := (if i ≤ t then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0)
    let B (i : ℤ) := if aggregateFullRemainderBit f z A i (o,u) v then (1 : ℝ) else 0
    let G (i : ℤ) := B i-(if z ≤ i then 1 else 0)
    (if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v then (1 : ℝ) else 0)-
      (if z ≤ 0 then 1 else 0) = G 0+F z+
        ∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1)) := by
  intro A t F B G
  rw [aggregate_full_stop_same_bit f z A (o,u) v hz₁ hz₂ (frozen_full_stop_agrees f hf hm U V hU hV (o,u))]
  change B t-(if z ≤ 0 then 1 else 0) = _
  have hlo : -(M : ℤ) ≤ L := by omega
  obtain ⟨ht₁,ht₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hlo
    (fun i => f.test u i (aggregatePrefix b A o i) = true)
  exact curvature_full_trial_expansion M z t (mem_Icc.mpr ⟨ht₁,ht₂.trans hHi⟩) B

end WindowTree

namespace WindowTree

/-- Above the sum of the two upper clips, both the feasible trial
and its full-stop representation have the forced value zero. -/
theorem curvature_trial_zero_above_clip {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (A : Row a.n)
    (o : AggregateOrders (initialSegment a.n b.m) A) (u v : Fin f.count)
    (hL : -(M : ℤ) ≤ L) (z : ℤ) (hz : 2*L < z) :
    aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v = false ∧
    aggregateFullRemainderBit f z A (aggregateFullFirstStopRank f A (o,u)) (o,u) v = false := by
  classical
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min L (z+M)
  have hlo : hi ≤ lo-1 := by dsimp [lo,hi]; omega
  have cutoff_zero (a b : ℤ) (h : b ≤ a) (P : ℤ → Prop) : clippedCutoff a b P = a := by
    unfold clippedCutoff
    have he : Ioc a b = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      exact (not_lt_of_ge ((mem_Ioc.mp hj).2.trans h)) (mem_Ioc.mp hj).1
    simp only [he,filter_empty,insert_empty,max'_singleton]
  have hStop : aggregateFirstStopRank f z A (o,u) = lo-1 :=
    cutoff_zero (lo-1) hi hlo _
  have hCap := (clippedCutoff_bounds (-(M : ℤ)) L hL
    (fun i => f.test u i (aggregatePrefix b A o i) = true)).2
  change aggregateFullFirstStopRank f A (o,u) ≤ L at hCap
  constructor
  · rw [hStop]
    simp only [aggregateRemainderBit,show ¬lo ≤ lo-1 by omega,lo,if_false]
  · unfold aggregateFullRemainderBit
    rw [if_neg (by omega),if_pos (by omega)]

/-- The exact frozen centered expansion also holds when the total
rank is above the upper clip. The contribution of the reference
rank remains in the centered bit. -/
theorem curvature_actual_frozen_trial_expansion_full {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ)) (z : ℤ) (hz : -2*(M : ℤ) ≤ z)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V))) (u v : Fin f.count) :
    let A := rankPairRow b hm (U,V)
    let t := aggregateFullFirstStopRank f A (o,u)
    let F (i : ℤ) := (if i ≤ t then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0)
    let B (i : ℤ) := if aggregateFullRemainderBit f z A i (o,u) v then (1 : ℝ) else 0
    let G (i : ℤ) := B i-(if z ≤ i then 1 else 0)
    (if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v then (1 : ℝ) else 0)-
      (if z ≤ 0 then 1 else 0) = G 0+F z+
        ∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1)) := by
  intro A t F B G
  by_cases hz' : z ≤ 2*L
  · exact curvature_actual_frozen_trial_expansion f hf hm hHi z hz hz' U V hU hV o u v
  · obtain ⟨h₁,h₂⟩ := curvature_trial_zero_above_clip f A o u v hLo z (not_le.mp hz')
    have he : (if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v
        then (1 : ℝ) else 0) = B t := by
      dsimp only [B,t]
      rw [h₁,h₂]
    rw [he]
    obtain ⟨ht₁,ht₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hLo
      (fun i => f.test u i (aggregatePrefix b A o i) = true)
    exact curvature_full_trial_expansion M z t (mem_Icc.mpr ⟨ht₁,ht₂.trans hHi⟩) B

end WindowTree
