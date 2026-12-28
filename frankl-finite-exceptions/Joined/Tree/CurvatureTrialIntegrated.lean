module

public import Joined.FrozenAggregateTrialLaw
public import Joined.FrozenOrderDisintegration
public import Joined.Tree.CurvatureTrialAveraging

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- A two-part row read from bounded positions in the frozen orders. -/
def curvatureTrialRow {n k l : ℕ} (e : Fin k ↪ Fin n) (f : Fin l ↪ Fin n)
    (s u t v : ℕ) : Row n :=
  orderedSegment e (Equiv.refl _) s u ∪ orderedSegment f (Equiv.refl _) t v

/-- The centered profiles evaluated on the prefix and the suffix at
any two explicitly specified offsets of a frozen split. -/
noncomputable def curvatureTrialProfilesAt {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) {k l : ℕ} (p : Fin k ↪ Fin a.n) (q : Fin l ↪ Fin a.n)
    (i j : ℤ) : ℝ × ℝ :=
  let k (i : ℤ) := ((b.K : ℤ)+i).toNat
  let l (i : ℤ) := ((b.g : ℤ)-i).toNat
  (curvatureTrialMeanProfile f i (curvatureTrialRow p q 0 (k i) 0 (l i)),
    curvatureTrialMeanProfile f j (curvatureTrialRow p q (k i) (k j) (l i) (l j)))

/-- The exact finite trial expansion evaluated on the two ambient
orders, with a joint test of their aggregate. This form allows the
single and double sums to be compared on their respective rank laws. -/
theorem curvature_trial_integrated_expansion {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
    {k l : ℕ} (hk : k ≤ b.m) (hl : l ≤ b.N) (z : ℤ) (hz : -2*(M : ℤ) ≤ z)
    (hsize : k+l = a.d+a.d) (hoff : (k : ℤ) = 2*(b.K : ℤ)+z)
    (hK : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ k)
    (hL : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ l)
    (w : Row a.n → ℝ) :
    let e (p : ChainOrders b) := ((Fin.castLEEmb hk).trans p.1.toEmbedding).trans (rankPairInside b hm)
    let g (p : ChainOrders b) := ((Fin.castLEEmb hl).trans p.2.toEmbedding).trans (rankPairOutside b hm)
    let T (p : Fin k ↪ Fin a.n) (q : Fin l ↪ Fin a.n) :=
      let F (i : ℤ) := (curvatureTrialProfilesAt f p q i (z-i)).1
      let G (i : ℤ) := (curvatureTrialProfilesAt f p q i (z-i)).2
      G 0+F z+∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1))
    (𝔼 A ∈ aggregateRank b z, aggregateTerm f z A*w A) =
      𝔼 p : ChainOrders b, T (e p) (g p)*w (univ.map (e p) ∪ univ.map (g p)) := by
  intro e g T
  rw [frozen_aggregate_rank_expectation b hm k l z hsize hoff]
  rw [frozen_two_order_uniform (Fin.castLEEmb hk) (Fin.castLEEmb hl)
    (fun p q => T (p.trans (rankPairInside b hm)) (q.trans (rankPairOutside b hm))*
      w (univ.map (p.trans (rankPairInside b hm)) ∪ univ.map (q.trans (rankPairOutside b hm))))]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  have hUk := (mem_powersetCard.mp hU).2
  have hVl := (mem_powersetCard.mp hV).2
  rw [dite_eq_left ⟨hUk,hVl⟩]
  rw [curvature_actual_trial_average_expansion f hf hm hLo hHi z hz U V
    (fun i hi => (hK i hi).trans_eq hUk.symm) (fun i hi => (hL i hi).trans_eq hVl.symm),expect_mul]
  generalize_proofs hU' hV'
  subst k
  subst l
  obtain ⟨E,hE⟩ := frozen_aggregate_segment_coordinates b hm U V
  symm
  refine expect_equiv E (fun p => by simp) (fun p _ => ?_)
  have hA (n d : ℕ) (X : Row n) (hd : X.card = d)
      (π : Equiv.Perm (Fin d)) : univ.map (π.toEmbedding.trans (X.orderEmbOfFin hd).toEmbedding) = X := by
    rw [← map_map,show univ.map π.toEmbedding = univ from map_univ_equiv π]
    exact map_orderEmbOfFin_univ X hd
  have hA₁ : univ.map ((p.1.toEmbedding.trans (U.orderEmbOfFin rfl).toEmbedding).trans
      (rankPairInside b hm)) = U.map (rankPairInside b hm) := by rw [← map_map,hA]
  have hA₂ : univ.map ((p.2.toEmbedding.trans (V.orderEmbOfFin rfl).toEmbedding).trans
      (rankPairOutside b hm)) = V.map (rankPairOutside b hm) := by rw [← map_map,hA]
  simp only [hA₁,hA₂,T,curvatureTrialProfilesAt,curvatureTrialRow,aggregatePrefix,aggregateRemainder,hE]
  rfl

end WindowTree
