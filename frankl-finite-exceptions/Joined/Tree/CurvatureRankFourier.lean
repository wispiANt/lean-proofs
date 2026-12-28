module

public import Joined.DisjointPrivateCovariance
public import Joined.Tree.CurvatureFourierLawTransfer

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- The normalized counting mass of an element of a finite set. -/
noncomputable def finiteCountingMass {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0

theorem finite_counting_mass_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (F : Ω → ℝ) :
    (∑ x, finiteCountingMass S x*F x) = 𝔼 x ∈ S, F x := by
  simp only [finiteCountingMass,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter,← mul_sum,expect_eq_sum_div_card,div_eq_inv_mul]

/-- The actual disjoint two-part law as a mass on a pair of rows. -/
noncomputable def rankDisjointMass {m n : ℕ} (a b k l : ℕ)
    (p q : Row m × Row n) : ℝ :=
  finiteCountingMass (slice m a) p.1 * finiteCountingMass (slice n b) p.2 *
    finiteCountingMass (p.1ᶜ.powersetCard k) q.1 * finiteCountingMass (p.2ᶜ.powersetCard l) q.2

/-- Private prefix resizing, with independent changes in the two
parts, as a discrete transition mass. -/
noncomputable def rankResizeMass {m n : ℕ} (a b k l : ℕ)
    (p q : Row m × Row n) : ℝ :=
  finiteCountingMass (prefixResizeRows a k p.1) q.1 *
    finiteCountingMass (prefixResizeRows b l p.2) q.2

theorem rank_disjoint_mass_sum {m n : ℕ} (a b k l : ℕ)
    (F : (Row m × Row n) → (Row m × Row n) → ℝ) :
    (∑ pq : (Row m × Row n) × (Row m × Row n),
        rankDisjointMass a b k l pq.1 pq.2*F pq.1 pq.2) =
      disjointRankMean a b k l (fun U V X Y => F (U,V) (X,Y)) := by
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  simp only [Fintype.sum_prod_type,rankDisjointMass,Last.Lev.realExpect,disjointRankMean]
  simp_rw [mul_assoc,← mul_sum,finite_counting_mass_sum]

theorem rank_resize_mass_sum {m n : ℕ} (a b k l : ℕ)
    (p : Row m × Row n) (F : (Row m × Row n) → ℝ) :
    (∑ q, rankResizeMass a b k l p q*F q) =
      disjointPrefixResize a b k l (fun U V => F (U,V)) p.1 p.2 := by
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  simp only [Fintype.sum_prod_type,rankResizeMass,Last.Lev.realExpect,disjointPrefixResize]
  simp_rw [mul_assoc,← mul_sum,finite_counting_mass_sum]

/-- Independently continuing the two central rows, then reading the
centered tests at their final ranks, has the Fourier comparison of
the actual paired continuation and the final disjoint law. -/
theorem curvature_private_rank_fourier :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ}
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (i j : ℤ) (hi : |i| ≤ (M : ℤ)) (hj : |j| ≤ (M : ℤ))
      (f g x y : Row b.m × Row b.N → ℝ) (hf : ∀ p, |f p| ≤ 1) (hg : ∀ p, |g p| ≤ 1)
      (h : ℝ → ℂ) (hcont : ContDiff ℝ 2 h) (hs : HasCompactSupport h),
    let Ω := Row b.m × Row b.N
    let k (z : ℤ) := ((b.K : ℤ)+z).toNat
    let l (z : ℤ) := ((b.g : ℤ)-z).toNat
    let w (pq : (Ω × Ω) × (Ω × Ω)) :=
      rankDisjointMass b.K b.g b.K b.g pq.1.1 pq.1.2 *
        rankResizeMass b.K b.g (k i) (l i) pq.1.1 pq.2.1 *
        rankResizeMass b.K b.g (k j) (l j) pq.1.2 pq.2.2
    let v (pq : Ω × Ω) := rankDisjointMass (k i) (l i) (k j) (l j) pq.1 pq.2
    ‖(∑ pq : (Ω × Ω) × (Ω × Ω),
        ((w pq*f pq.2.1*g pq.2.2 : ℝ) : ℂ)*h (x pq.2.1+y pq.2.2)) -
      (∑ pq : Ω × Ω, ((v pq*f pq.1*g pq.2 : ℝ) : ℂ)*h (x pq.1+y pq.2))‖ ≤
      C*(M : ℝ)/min b.K b.g*(∫ ξ, ‖𝓕 h ξ‖) := by
  obtain ⟨K₀,C,hC,hRank⟩ := disjoint_private_rank_covariance_bound
  refine ⟨K₀,4*C,by positivity,?_⟩
  intro a b M hKM hgM hKi hgi hK₀' i j hi hj f g x y hf hg h hcont hs Ω k l w v
  have hScale : 4*(C*(M : ℝ)/min b.K b.g) = (4*C)*(M : ℝ)/min b.K b.g := by ring
  rw [← hScale]
  refine curvature_fourier_law_difference univ univ
    (fun pq => w pq*f pq.2.1*g pq.2.2) (fun pq => v pq*f pq.1*g pq.2)
    (fun pq => x pq.2.1) (fun pq => y pq.2.2) (fun pq => x pq.1) (fun pq => y pq.2)
    h (C*(M : ℝ)/min b.K b.g) hcont hs ?_
  intro F G hF hG
  let f' (p : Ω) := f p*F (x p)
  let g' (p : Ω) := g p*G (y p)
  have hF' (p : Ω) : |f' p| ≤ 1 := by
    rw [show f' p = _ from rfl,abs_mul]
    exact (mul_le_mul (hf p) (hF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG' (p : Ω) : |g' p| ≤ 1 := by
    rw [show g' p = _ from rfl,abs_mul]
    exact (mul_le_mul (hg p) (hG _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₁ : (∑ pq : (Ω × Ω) × (Ω × Ω), w pq*f pq.2.1*g pq.2.2*F (x pq.2.1)*G (y pq.2.2)) =
      disjointRankMean b.K b.g b.K b.g (fun U V X Y =>
        disjointPrefixResize b.K b.g (k i) (l i) (fun U V => f' (U,V)) U V *
        disjointPrefixResize b.K b.g (k j) (l j) (fun U V => g' (U,V)) X Y) := by
    rw [← rank_disjoint_mass_sum b.K b.g b.K b.g (fun p q =>
      disjointPrefixResize b.K b.g (k i) (l i) (fun U V => f' (U,V)) p.1 p.2 *
      disjointPrefixResize b.K b.g (k j) (l j) (fun U V => g' (U,V)) q.1 q.2)]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro p _
    rw [← rank_resize_mass_sum b.K b.g (k i) (l i) p.1 f',
      ← rank_resize_mass_sum b.K b.g (k j) (l j) p.2 g']
    let A (q : Ω) := rankResizeMass b.K b.g (k i) (l i) p.1 q*f' q
    let B (r : Ω) := rankResizeMass b.K b.g (k j) (l j) p.2 r*g' r
    let W := rankDisjointMass b.K b.g b.K b.g p.1 p.2
    have he : W*((∑ q,A q)*(∑ r,B r)) = ∑ qr : Ω × Ω,W*(A qr.1*B qr.2) := by
      rw [Fintype.sum_prod_type (f := fun qr : Ω × Ω => W*(A qr.1*B qr.2))]
      simp only [← mul_sum,← sum_mul]
    change _ = W*((∑ q,A q)*(∑ r,B r))
    rw [he]
    exact sum_congr rfl fun qr _ => by dsimp only [w,f',g',W,A,B]; ring
  have h₂ : (∑ pq : Ω × Ω, v pq*f pq.1*g pq.2*F (x pq.1)*G (y pq.2)) =
      disjointRankMean (k i) (l i) (k j) (l j) (fun U V X Y => f' (U,V)*g' (X,Y)) := by
    rw [← rank_disjoint_mass_sum (k i) (l i) (k j) (l j) (fun p q => f' p*g' q)]
    exact sum_congr rfl fun pq _ => by dsimp only [v,f',g']; ring
  rw [h₁,h₂]
  exact hRank hKM hgM hKi hgi hK₀' i j hi hj
    (fun U V => f' (U,V)) (fun X Y => g' (X,Y)) (fun U V => hF' _) (fun X Y => hG' _)

end WindowTree
