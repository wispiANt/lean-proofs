module

public import Joined.FrozenOrderDisintegration
public import Joined.FrozenPairSurvival

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Read one child to its cutoff and then read the second child in
the same two orders immediately after the first. -/
noncomputable def greedyOrderCutoffSum {m N n : ℕ}
    (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n) (K g M : ℕ) (L : ℤ)
    (P Q : ℤ → Row n → Prop) : ℤ :=
  let i := clippedCutoff (-(M : ℤ)) L fun i =>
    P i (orderedSegment e (Equiv.refl _) 0 ((K : ℤ)+i).toNat ∪
      orderedSegment f (Equiv.refl _) 0 ((g : ℤ)-i).toNat)
  i + clippedCutoff (-(M : ℤ)) L (fun j =>
    Q j (orderedSegment e (Equiv.refl _) ((K : ℤ)+i).toNat ((K : ℤ)+j).toNat ∪
      orderedSegment f (Equiv.refl _) ((g : ℤ)-i).toNat ((g : ℤ)-j).toNat))

/-- On a frozen aggregate, an admissible split is tried at the
last successful feasible rank of the first child. -/
noncomputable def frozenOrderPairPass {m N n : ℕ}
    (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n) (K g M : ℕ) (L z : ℤ)
    (P Q : ℤ → Row n → Prop) : Prop :=
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min L (z - (-(M : ℤ)))
  let i := clippedCutoff (lo-1) hi fun i =>
    P i (orderedSegment e (Equiv.refl _) 0 ((K : ℤ)+i).toNat ∪
      orderedSegment f (Equiv.refl _) 0 ((g : ℤ)-i).toNat)
  lo ≤ i ∧ (z-i ≤ -(M : ℤ) ∨
    Q (z-i) (orderedSegment e (Equiv.refl _) ((K : ℤ)+i).toNat ((K : ℤ)+z-i).toNat ∪
      orderedSegment f (Equiv.refl _) ((g : ℤ)-i).toNat ((g : ℤ)-(z-i)).toNat))

set_option maxHeartbeats 900000 in
open Classical in
/-- The frozen conditional pair probability has exactly the
greedy survival mean. Here the two rank tests can differ, so the
identity also applies with each pair of private choices fixed. -/
theorem frozen_pair_marginal_on_ordered_parts {m N n K g M : ℕ} {L : ℤ}
    (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n)
    (P Q : ℤ → Row n → Prop) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (hK : M ≤ K) (hg : L ≤ (g : ℤ))
    (hk : (2*(K : ℤ)+z).toNat ≤ m) (hl : (2*(g : ℤ)-z).toNat ≤ N)
    (hBottomP : ∀ U, P (-(M : ℤ)) U)
    (hBottomQ : ∀ V, Q (-(M : ℤ)) V)
    (hNestP : ∀ π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
        P j (orderedSegment e π.1 0 ((K : ℤ)+j).toNat ∪
          orderedSegment f π.2 0 ((g : ℤ)-j).toNat) →
        P i (orderedSegment e π.1 0 ((K : ℤ)+i).toNat ∪
          orderedSegment f π.2 0 ((g : ℤ)-i).toNat))
    (hNestQ : ∀ π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      ∀ s ∈ Icc (-(M : ℤ)) L, ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
        Q j (orderedSegment e π.1 ((K : ℤ)+s).toNat ((K : ℤ)+j).toNat ∪
          orderedSegment f π.2 ((g : ℤ)-s).toNat ((g : ℤ)-j).toNat) →
        Q i (orderedSegment e π.1 ((K : ℤ)+s).toNat ((K : ℤ)+i).toNat ∪
          orderedSegment f π.2 ((g : ℤ)-s).toNat ((g : ℤ)-i).toNat)) :
    let k := (2*(K : ℤ)+z).toNat
    let l := (2*(g : ℤ)-z).toNat
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      if z ≤ greedyOrderCutoffSum (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans f)
        K g M L P Q then (1 : ℝ) else 0) =
      𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l,
        if h : U.card = k ∧ V.card = l then
          𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
            if frozenOrderPairPass
                ((π.1.toEmbedding.trans (U.orderEmbOfFin h.1).toEmbedding).trans e)
                ((π.2.toEmbedding.trans (V.orderEmbOfFin h.2).toEmbedding).trans f)
                K g M L z P Q then (1 : ℝ) else 0
        else 0 := by
  classical
  intro k l
  let F (s : Fin k ↪ Fin m) (t : Fin l ↪ Fin N) :=
    if frozenOrderPairPass (s.trans e) (t.trans f) K g M L z P Q then (1 : ℝ) else 0
  have hSegment {m n : ℕ} (e : Fin m ↪ Fin n) (π : Equiv.Perm (Fin m)) (s v : ℕ) :
      orderedSegment (π.toEmbedding.trans e) (Equiv.refl _) s v = orderedSegment e π s v := by
    simp only [orderedSegment, Equiv.refl_toEmbedding, Function.Embedding.refl_trans]
  have hEq (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :
      (if z ≤ greedyOrderCutoffSum (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans f)
        K g M L P Q then (1 : ℝ) else 0) =
          F ((Fin.castLEEmb hk).trans π.1.toEmbedding)
            ((Fin.castLEEmb hl).trans π.2.toEmbedding) := by
    have h := frozen_pair_survival_on_orders (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans f)
      P Q z hz₁ hz₂ hK hg hk hl hBottomP hBottomQ
      (by simpa only [hSegment] using hNestP π)
      (by simpa only [hSegment] using hNestQ π)
    have h' : z ≤ greedyOrderCutoffSum (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans f)
        K g M L P Q ↔
      frozenOrderPairPass (((Fin.castLEEmb hk).trans π.1.toEmbedding).trans e)
        (((Fin.castLEEmb hl).trans π.2.toEmbedding).trans f) K g M L z P Q := by
      simpa only [greedyOrderCutoffSum,frozenOrderPairPass,Function.Embedding.trans_assoc] using h
    by_cases hx : z ≤ greedyOrderCutoffSum (π.1.toEmbedding.trans e) (π.2.toEmbedding.trans f) K g M L P Q
    · simp only [F,if_pos hx,if_pos (h'.mp hx)]
    · simp only [F,if_neg hx,if_neg (mt h'.mpr hx)]
  rw [expect_congr rfl (fun π _ => hEq π)]
  exact frozen_two_order_uniform (Fin.castLEEmb hk) (Fin.castLEEmb hl) F

end WindowRanks
