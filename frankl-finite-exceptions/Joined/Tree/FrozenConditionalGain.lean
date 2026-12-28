module

public import Joined.Tree.ActualPairGain
public import Joined.Tree.FrozenPairWeightedMean

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- A frozen trial probability is a finite mean of its Boolean
passing tests, on any unordered aggregate. -/
theorem frozen_pair_probability_unit_interval {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (test : Row n → Prop) (z : ℤ) (U : Row m) (V : Row N) :
    frozenPairProbability σ τ K g M L test z U V ∈ Set.Icc 0 1 := by
  unfold frozenPairProbability
  constructor
  · exact expect_nonneg fun p _ => by split <;> norm_num
  · rw [← Fintype.expect_const (ι := Equiv.Perm (Fin U.card) × Equiv.Perm (Fin V.card)) (1 : ℝ)]
    exact expect_le_expect fun p _ => by split <;> norm_num

/-- A frozen conditional trial may be paired with any function
of the unordered aggregate. Here the weight is lifted back to
the same full orders, as needed for comparing two continuations. -/
theorem frozen_full_order_pairing {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (test : Row n → Prop) (z : ℤ)
    (hI : (2*(K : ℤ)+z).toNat ≤ m) (hO : (2*(g : ℤ)-z).toNat ≤ N)
    (w : Row m → Row N → ℝ) :
    let A := univ.map (Fin.castLEEmb hI)
    let B := univ.map (Fin.castLEEmb hO)
    let F (p : OrderPair m N) :=
      @ite ℝ (frozenPairTrial ((Fin.castLEEmb hI).trans (p.1.toEmbedding.trans σ))
        ((Fin.castLEEmb hO).trans (p.2.toEmbedding.trans τ)) K g M L test z)
        (Classical.propDecidable _) 1 0
    let H := frozenPairProbability σ τ K g M L test z
    (𝔼 p : OrderPair m N, F p*w (p.1 • A) (p.2 • B)) =
      𝔼 p : OrderPair m N, H (p.1 • A) (p.2 • B)*w (p.1 • A) (p.2 • B) := by
  intro A B F H
  have ha : A ∈ slice m (2*(K : ℤ)+z).toNat := mem_powersetCard.mpr
    ⟨subset_univ _,by rw [show A = _ from rfl,card_map,card_univ,Fintype.card_fin]⟩
  have hb : B ∈ slice N (2*(g : ℤ)-z).toNat := mem_powersetCard.mpr
    ⟨subset_univ _,by rw [show B = _ from rfl,card_map,card_univ,Fintype.card_fin]⟩
  have hrel {a b : ℕ} (e : Fin a ↪ Fin b) (p : Equiv.Perm (Fin b)) :
      p • univ.map e = univ.map (e.trans p.toEmbedding) := by
    rw [← image_smul]
    change (univ.map e).image (p.toEmbedding : Fin b → Fin b) = _
    rw [← map_eq_image,map_map]
  have hf := frozen_pair_probability_pairing (K := K) (g := g) (M := M) (L := L) σ τ test z hI hO w
  have he : (𝔼 p : OrderPair m N, F p*w (p.1 • A) (p.2 • B)) =
      𝔼 U ∈ slice m (2*(K : ℤ)+z).toNat, 𝔼 V ∈ slice N (2*(g : ℤ)-z).toNat,
        H U V*w U V := by
    let F₀ (p : OrderPair m N) :=
      if frozenPairTrial (((Fin.castLEEmb hI).trans p.1.toEmbedding).trans σ)
        (((Fin.castLEEmb hO).trans p.2.toEmbedding).trans τ) K g M L test z then (1 : ℝ) else 0
    calc
      _ = 𝔼 p : OrderPair m N, F₀ p*w (univ.map ((Fin.castLEEmb hI).trans p.1.toEmbedding))
          (univ.map ((Fin.castLEEmb hO).trans p.2.toEmbedding)) := by
        refine expect_congr rfl fun p _ => ?_
        simp only [A,B,hrel,F,F₀,Function.Embedding.trans_assoc]
        split_ifs with h <;> simp only [h,ite_true,ite_false]
      _ = _ := hf
  rw [he]
  symm
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 p : Equiv.Perm (Fin m), 𝔼 V ∈ slice N (2*(g : ℤ)-z).toNat,
        H (p • A) V*w (p • A) V := expect_congr rfl fun p _ =>
      uniform_permuted_row hb (fun V => H (p • A) V*w (p • A) V)
    _ = _ := uniform_permuted_row ha (fun U => 𝔼 V ∈ slice N (2*(g : ℤ)-z).toNat, H U V*w U V)

set_option maxHeartbeats 850000 in
/-- The actual pair gain is the sum of conditional Bernoulli
variances evaluated on the full uniformly permuted orders. -/
theorem actual_pair_gain_full_order_sum {m N n : ℕ} (A : CompletedOrderData m N n)
    (hroom : ∀ z ∈ Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L),
      (2*(A.K : ℤ)+z).toNat ≤ m ∧ (2*(A.g : ℤ)-z).toNat ≤ N)
    (I : ℤ → Finset (Fin m)) (O : ℤ → Finset (Fin N))
    (hI : ∀ z ∈ Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L),
      (I z).card = (2*(A.K : ℤ)+z).toNat)
    (hO : ∀ z ∈ Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L),
      (O z).card = (2*(A.g : ℤ)-z).toNat) :
    let test := clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
    let H z := frozenPairProbability A.inside A.outside A.K A.g A.M A.L test z
    A.pairGain = ∑ z ∈ Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L),
      𝔼 p : OrderPair m N, H z (p.1 • I z) (p.2 • O z)*(1-H z (p.1 • I z) (p.2 • O z)) := by
  intro test H
  let S := Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L)
  let f (z : ℤ) (U : Row m) (V : Row N) := H z U V*(1-H z U V)
  have he (z : ℤ) (hz : z ∈ S) :
      (𝔼 p : OrderPair m N, f z (p.1 • I z) (p.2 • O z)) =
        𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat, 𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat, f z U V := by
    let k := (2*(A.K : ℤ)+z).toNat
    let l := (2*(A.g : ℤ)-z).toNat
    have hi : I z ∈ slice m k := mem_powersetCard.mpr ⟨subset_univ _,hI z hz⟩
    have ho : O z ∈ slice N l := mem_powersetCard.mpr ⟨subset_univ _,hO z hz⟩
    rw [← univ_product_univ,expect_product]
    calc
      _ = 𝔼 p : Equiv.Perm (Fin m), 𝔼 V ∈ slice N l, f z (p • I z) V :=
        expect_congr rfl fun p _ => uniform_permuted_row ho (f z (p • I z))
      _ = _ := uniform_permuted_row hi (fun U => 𝔼 V ∈ slice N l, f z U V)
  calc
    _ = ∑ z ∈ S, (𝔼 U ∈ slice m (2*(A.K : ℤ)+z).toNat,
      𝔼 V ∈ slice N (2*(A.g : ℤ)-z).toNat, f z U V) := rfl
    _ = _ := sum_congr rfl fun z hz => (he z hz).symm

end WindowTree
