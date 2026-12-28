module

public import Joined.Tree.RankBalance
public import Joined.Tree.RejectionInduction

@[expose] public section

open Finset

namespace WindowTree

/-- Combine clipped rank mass balance with the tree bound to obtain
the precise scalar rejection recurrence at k, with l = floor(k/8q).
The positive-tail and positive-moment inputs are from §22.4. -/
theorem rank_rejection_recurrence_at (q k L : ℕ) (h2M : 2*(4*q*L) ≤ k)
    (s H A γ tailCoeff D : ℝ)
    (hs : 0 < s) (hH : 0 ≤ H) (hA : 0 ≤ A) (hD : 0 ≤ D) (hcoeff : 0 ≤ tailCoeff)
    (wpos wneg f d : ℕ → ℝ) (U : ℝ) (p : ℕ)
    (haccept : ∀ i ∈ range L, 0 ≤ f (i+1))
    (hreject : ∀ i ∈ range (4*q*L), 0 ≤ d i) (hdk : 0 ≤ d k)
    (hpositive : ∀ i ∈ range L, wpos (i+1) ≤ 1+H*(i+1))
    (hnegative : ∀ i ∈ range (4*q*L), 1-H*i ≤ wneg i)
    (htailW : ∀ j ∈ Icc (4*q*L) k, 1/2 ≤ wneg j)
    (htailD : ∀ j ∈ Icc (4*q*L) k, d k ≤ d j)
    (hbalance : (∑ i ∈ range (4*q*L), wneg i * d i) +
      (∑ i ∈ Icc (4*q*L) k, wneg i * d i) ≤
      (∑ i ∈ range L, wpos (i+1) * f (i+1))+U)
    (hU : U ≤ tailCoeff * s*(s/L)^p)
    (hpos : H*(∑ i ∈ range L, (i+1)*f (i+1)) ≤ D*(1+H*s^2))
    (htree : (∑ i ∈ range L, f (i+1)) - (∑ i ∈ range (4*q*L), d i) ≤
      A*(1+H*s^2) + γ*k*d L)
    :
    (k : ℝ)*d k ≤ 4*(A+D+tailCoeff)*(1+H*s^2+s*(s/L)^p) +
      4*γ*k*d L + 4*H*(∑ i ∈ range (4*q*L), (i : ℝ)*d i) := by
  have ht := negative_tail_gap _ _ h2M wneg d (1/2) (by norm_num) hdk htailW htailD
  have hm := clipped_rank_mass_balance (4*q*L) L wpos wneg f d U
    (∑ j ∈ Icc (4*q*L) k, wneg j*d j) H haccept hreject hpositive hnegative hbalance
  have hrec : (k : ℝ)*d k ≤
      4*(A*(1+H*s^2)+γ*k*d L + tailCoeff*s*(s/L)^p +
        D*(1+H*s^2) + H*(∑ i ∈ range (4*q*L), (i : ℝ)*d i)) := by
    nlinarith only [ht,hm,htree,hU,hpos]
  have hB : 0 ≤ 1+H*s^2 := by positivity
  have hx : 0 ≤ s*(s/L)^p := by positivity
  have hmajor :
      A*(1+H*s^2)+tailCoeff*s*(s/L)^p+D*(1+H*s^2) ≤
        (A+D+tailCoeff)*(1+H*s^2+s*(s/L)^p) := by
    nlinarith only [mul_nonneg (add_nonneg hA hD) hx,
      mul_nonneg hcoeff hB]
  linarith only [hrec,hmajor]


/-- The constant multiplying the boundary rejection can be made small
enough for induction by choosing an even q. The factor q^(1−J) wins
against the loss of (16q)^p as soon as J≥p+2. -/
theorem rejection_choose_group_count (J p : ℕ) (hJ : p+2 ≤ J)
    (C : ℝ) :
    ∃ q : ℕ, Even q ∧ 1000*J < q ∧
      (C/(q : ℝ)^(J-1))*(16*q : ℝ)^p ≤ 1/4 := by
  obtain ⟨q₀,hq₀⟩ := exists_nat_gt (max (1000*J : ℝ) (4*C*(16 : ℝ)^p))
  let q := 2*(q₀+1)
  have hQ : (q₀ : ℝ) ≤ q := by
    dsimp [q]
    push_cast
    linarith [show (0 : ℝ) ≤ q₀ from Nat.cast_nonneg _]
  have hlarge := ((le_max_left _ _).trans_lt hq₀).trans_le hQ
  have hsmall := ((le_max_right _ _).trans_lt hq₀).trans_le hQ
  have hq1 : (1 : ℝ) ≤ q := by
    dsimp [q]
    push_cast
    linarith [show (0 : ℝ) ≤ q₀ from Nat.cast_nonneg _]
  have hqpos : (0 : ℝ) < q := by linarith
  refine ⟨q,⟨q₀+1,by dsimp [q]; omega⟩,by exact_mod_cast hlarge,?_⟩
  have hpow : (q : ℝ)^p*(q : ℝ) ≤ (q : ℝ)^(J-1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hpre := mul_le_mul_of_nonneg_left hsmall.le (show 0 ≤ (q : ℝ)^p by positivity)
  rw [mul_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hqpos _)]
  nlinarith only [hpow,hpre]


/-- Complete the scalar induction from the rank weights and the tree
and upper-tail inputs. The constants are uniform in the width and in
the range of ranks for which the rank comparisons hold. -/
theorem rejection_rank_tail_from_tree (q p : ℕ) (hq : 0 < q) (hp : 3 ≤ p)
    (A γ D C : ℝ) (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hclose : (4*γ)*(16*q : ℝ)^p ≤ 1/4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (R : ℕ) (s H : ℝ) (d : ℕ → ℝ),
      1 ≤ s → 0 ≤ H → 4*H*R ≤ 1/4 → (∀ j, 0 ≤ d j) →
      (∀ j, 1 ≤ j → j ≤ R → d j ≤ 1) →
      (∀ k : ℕ, 1 ≤ k → k ≤ R → s ≤ (k : ℝ) → 16*q ≤ k →
        let L := k/(8*q)
        let M := 4*q*L
        let B := 1+H*s^2
        ∃ wpos wneg f : ℕ → ℝ, ∃ U : ℝ,
          (∀ i ∈ range L, 0 ≤ f (i+1)) ∧
          (∀ i ∈ range L, wpos (i+1) ≤ 1+H*(i+1)) ∧
          (∀ i ∈ range M, 1-H*i ≤ wneg i) ∧
          (∀ j ∈ Icc M k, 1/2 ≤ wneg j) ∧
          (∀ j ∈ Icc M k, d k ≤ d j) ∧
          ((∑ i ∈ range M, wneg i*d i) + (∑ i ∈ Icc M k, wneg i*d i) ≤
            (∑ i ∈ range L, wpos (i+1)*f (i+1))+U) ∧
          U ≤ C*s*(s/L)^p ∧
          H*(∑ i ∈ range L, (i+1)*f (i+1)) ≤ D*B ∧
          (∑ i ∈ range L, f (i+1))-(∑ i ∈ range M, d i) ≤ A*B+γ*k*d L) →
      ∀ k, 1 ≤ k → k ≤ R → d k ≤ C'*((s/k)^p+(1+H*s^2)/k) := by
  obtain ⟨C',hC',hind⟩ := rejection_tail_induction_uniform q p hq hp
    (4*(A+D+C)) (4*γ) 4 (by positivity) (by positivity) (by norm_num) hclose
  refine ⟨C',hC',fun R s H d hs hH hwidth hd hunit hdata => ?_⟩
  apply hind R s H d hs hH hwidth hunit
  intro k hk hkR hks hkq
  let L := k/(8*q)
  let M := 4*q*L
  have hM : 2*M ≤ k := by
    have ht := Nat.div_mul_le_self k (8*q)
    dsimp [L,M]
    nlinarith
  obtain ⟨wpos,wneg,f,U,hacc,hpos,hneg,hW,hD',hbal,hU,hpos',htree⟩ := hdata k hk hkR hks hkq
  have ht := rank_rejection_recurrence_at q k L hM s H A γ C D (by linarith) hH hA hD hC
    wpos wneg f d U p hacc (fun i _ => hd i) (hd k) hpos hneg hW hD' hbal hU hpos' htree
  have hsumm : (∑ i ∈ range M, (i : ℝ)*d i) ≤
      ∑ i ∈ range M, ((i+1 : ℕ) : ℝ)*d (i+1) := by
    have he : (∑ i ∈ range (M+1), (i : ℝ)*d i) =
        ∑ i ∈ range M, ((i+1 : ℕ) : ℝ)*d (i+1) := by
      rw [sum_range_succ']; simp
    rw [← he,sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hd M))
  change (k : ℝ)*d k ≤ _ at ht ⊢
  exact ht.trans (by
    have hh := mul_le_mul_of_nonneg_left hsumm (show 0 ≤ 4*H by positivity)
    dsimp only [L,M] at hh ⊢
    linarith only [hh])

end WindowTree
