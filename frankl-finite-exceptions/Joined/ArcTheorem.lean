module

public import Joined.ArcProbability
public import Joined.RankStatements

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- The finite §22.3(2) estimate, with size constraints stated in the
units of the two split populations. -/
theorem rank_arc_bound {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (ha : Admissible a D) (shift j : ℕ)
    (hr : 10 ≤ a.r) (ht : 1 ≤ a.t) (hu : 0 ≤ a.u) (hK₂ : 2 ≤ b.K)
    (hK : b.K ≤ a.d) (hsplit : b.m = width a b.K + shift)
    (hm : b.m ≤ a.n) (hmi : 18432 ≤ b.m) (hmo : 18432 ≤ b.N)
    (hsize : 5 * (b.g + b.K) ≤ b.N)
    (hj : shift < j) (hjg : j ≤ b.g) (hjk : j ≤ a.r * b.K / 10) :
    b.p D j ≤ 16 * (a.r : ℝ)^4 * (b.reject D ((j - shift - 1) / (a.r - 1)))^2 := by
  let q := a.r - 1
  let ex := j - shift - 1
  let l := ex / q
  have hq : q + 1 = a.r := by omega
  have hq₂ : a.r ≤ 2 * q := by omega
  have h10j : 10 * j ≤ a.r * b.K := by omega
  have h10K : 10 * b.K ≤ a.r * b.K := Nat.mul_le_mul_right _ hr
  have h10ex : 10 * ex ≤ a.r * b.K := by omega
  have hlq : l * q ≤ ex := Nat.div_mul_le_self _ _
  have hl : 5 * l ≤ b.K := by
    by_contra hn
    have hlt : a.r * b.K < a.r * (5 * l) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hle := Nat.mul_le_mul_right (5 * l) hq₂
    have hle' := Nat.mul_le_mul_left 10 hlq
    nlinarith
  have hdef (i : ℕ) : partnerDeficit q ex i ≤ b.K := by
    unfold partnerDeficit
    change l + (if i < ex % q then 1 else 0) ≤ b.K
    split <;> omega
  have hsmall : 5 * (b.K + j) ≤ b.m := by
    rw [hsplit, width]
    omega
  have hk_m : b.K ≤ b.m := by omega
  have hfit (i : ℕ) (_ : i < q) : partnerDeficit q ex i ≤ b.K ∧
      b.g + partnerDeficit q ex i ≤ b.N - (b.g - j) :=
    ⟨hdef i, by have := hdef i; omega⟩
  obtain ⟨A, hA, B, hB, hmss⟩ := rank_arc_certificate b shift j (by omega) ht hu
    hm hK hsplit hj hjg hfit
  have hai : prefixCount b.m A = b.K + j := by
    have hh := (mem_filter.mp hA).2
    unfold Split.offset at hh
    omega
  have hbi (i : Fin q) : prefixCount b.m (B i) = b.K - partnerDeficit q ex i := by
    have hh := (mem_filter.mp (hB i).1).2
    change (prefixCount b.m (B i) : ℤ) - b.K = -(partnerDeficit q ex i : ℤ) at hh
    omega
  have hsa : 5 * prefixCount b.m A ≤ b.m ∧
      5 * (a.d - prefixCount b.m A) ≤ b.N := by
    rw [hai]
    have he := hsmall
    unfold Split.g at hsize
    omega
  have hsb (i : Fin q) : 5 * prefixCount b.m (B i) ≤ b.m ∧
      5 * (a.d - prefixCount b.m (B i)) ≤ b.N := by
    rw [hbi]
    have he := hdef i
    unfold Split.g at hsize
    omega
  refine covering_rank_tail_bound b D ha j hq l (fun i => partnerDeficit q ex i)
    A B hA hB hmss hmi hmo hsa hsb ?_
  intro i
  have hBi := (hB i).1
  unfold partnerDeficit at hBi ⊢
  change B i ∈ b.rank (-((l + (if i.val < ex % q then 1 else 0) : ℕ) : ℤ)) at hBi
  change b.reject D (l + (if i.val < ex % q then 1 else 0)) ≤ b.reject D l
  by_cases hi : i.val < ex % q
  · simp only [ite_eq_left hi] at hBi ⊢
    exact reject_succ_le_of_nonempty_rank b D hD hm hk_m (by omega) l (B i) hBi
  · simp [hi]

/-- §22.3(2), uniform in all the indicated positive ranks on every
sublinear shifted split. -/
theorem rank_tail_quadratic (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_22_3b c₁ := by
  intro s K shift hs hshift
  obtain ⟨hbase, hr, _, hwidth, hA, _⟩ := hs
  obtain ⟨hK, hgK, hab, _⟩ := hA
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / c₁)
  have hC₁ : (1 : ℝ) ≤ (C : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hC |>.le
  have hCpos : 1 ≤ C := by
    by_contra h
    have : C = 0 := by omega
    norm_num [this] at hC₁
  have hR := (tendsto_atTop.mp hr) (18432 + 20 * (C + 1))
  have hKL := (tendsto_atTop.mp hK) (4 * C + 2)
  have hAB := (tendsto_order.mp hab).2 1 (by norm_num)
  have hshift' := hshift 1 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hbase, hwidth, hgK, hR, hKL, hAB, hshift'] with i hi hw hg' hri hKi habi hBi
  let a := s.params i
  let v := shiftedSplit a (K i) (shift i)
  let pure := Split.pure a (K i)
  change 18432 + 20 * (C + 1) ≤ a.r at hri
  change K i ≤ a.d ∧ pure.m < a.n at hw
  obtain ⟨hvalid, _, hu, _, hD, hAdm, _⟩ := hi
  have ht : 1 ≤ a.t := hvalid.2.1
  have hK₂ : 2 ≤ K i := by omega
  have hKg : K i ≤ C * v.g := by
    have hg'' : c₁ * (K i : ℝ) ≤ v.g := hg'
    have hh := mul_le_mul_of_nonneg_right hC₁ (show 0 ≤ (K i : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hg'' (show 0 ≤ (C : ℝ) by positivity)
    exact_mod_cast (show (K i : ℝ) ≤ (C : ℝ) * (v.g : ℝ) by nlinarith)
  have hg₄ : 4 ≤ v.g := by
    by_contra hg₄
    have hh := Nat.mul_le_mul_left C (show v.g ≤ 3 by omega)
    omega
  have hsh : shift i ≤ a.r := by
    change |((shift i : ℕ) : ℝ)| ≤ 1 * |(a.r : ℝ)| at hBi
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] at hBi
    exact_mod_cast hBi
  have hmp : 0 < (pure.m : ℝ) := by
    change (0 : ℝ) < (width a (K i) : ℕ)
    exact_mod_cast (show 0 < width a (K i) by unfold width; omega)
  have hnp : 0 < (pure.N : ℝ) := by
    have hh : 0 < pure.N := Nat.sub_pos_of_lt hw.2
    exact_mod_cast hh
  have hα : 0 ≤ pure.α := by
    unfold Split.α Split.a
    rw [← mul_div_assoc]
    apply sub_nonneg.mpr
    apply (div_le_one hmp).mpr
    exact_mod_cast (show a.r * K i ≤ width a (K i) by unfold width; omega)
  have hβ : pure.β < 1 := by
    change pure.α + pure.β < 1 at habi
    linarith
  have hrg : a.r * v.g ≤ 2 * pure.N := by
    unfold Split.β Split.e at hβ
    rw [← mul_div_assoc] at hβ
    have hh : ((a.r : ℝ) * pure.g) / pure.N ≤ 2 := by linarith
    exact_mod_cast ((div_le_iff₀ hnp).mp hh)
  have hr₄ := Nat.mul_le_mul_left a.r hg₄
  rw [Nat.mul_comm a.r 4] at hr₄
  have hrG : (20 * (C + 1)) * v.g ≤ a.r * v.g :=
    Nat.mul_le_mul_right _ (by omega)
  have hgg : 10 * (v.g + K i) + 2 * shift i ≤ a.r * v.g := by
    nlinarith
  have hneed : 5 * (v.g + K i) + shift i ≤ pure.N := by omega
  have hpure : pure.m + pure.N = a.n := Nat.add_sub_of_le hw.2.le
  have hvm : v.m = pure.m + shift i := rfl
  have hmv : v.m ≤ a.n := by omega
  have hN : v.N = pure.N - shift i := by
    change a.n - v.m = pure.N - shift i
    omega
  have hsize : 5 * (v.g + v.K) ≤ v.N := by change 5 * (v.g + K i) ≤ v.N; omega
  have hnBig : 18432 ≤ v.N := by
    rw [hN]
    omega
  have hmBig : 18432 ≤ v.m := by
    have hprod : a.r ≤ a.r * K i := by
      simpa using Nat.mul_le_mul_left a.r (show 1 ≤ K i by omega)
    have he : v.m = a.t + a.r * K i + shift i := rfl
    omega
  change ∀ j : ℕ, shift i < j → j ≤ min v.g (a.r * K i / 10) →
    v.p (s.family i) j ≤
      16 * (a.r : ℝ)^4 * (v.reject (s.family i) ((j - shift i - 1) / (a.r - 1)))^2
  intro j hj hj'
  exact rank_arc_bound v (s.family i) hD hAdm (shift i) j (by omega) ht hu hK₂
    hw.1 rfl hmv hmBig hnBig hsize hj (le_min_iff.mp hj').1 (le_min_iff.mp hj').2

end WindowRanks
