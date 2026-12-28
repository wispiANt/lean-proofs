module

public import Joined.EntropyEvent
public import Joined.PoolCapacity
public import Joined.PoolPrescribed
public import Joined.PositiveRankTail
public import Joined.RankPairEncoding
public import Joined.ShortTargetWitness

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
noncomputable def acceptedRankPairs {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) : Finset (RowPair b.m b.N) :=
  (productSlice b.m b.N k l).filter (fun X => rankPairRow b hm X ∈ D)

theorem accepted_rank_pair_density {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l : ℕ) (hkl : k+l = a.d) :
    density (productSlice b.m b.N k l) (· ∈ acceptedRankPairs b hm D k l) =
      b.p D ((k : ℤ)-b.K) := by
  classical
  rw [← rankPairRow_density b hm k l hkl D]
  unfold density acceptedRankPairs
  rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]

theorem rejected_rank_pair_density {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (k l s : ℕ) (hkl : k+l = a.d) (hk : (k : ℤ)-b.K = -(s : ℤ)) :
    density (productSlice b.m b.N k l) (· ∉ acceptedRankPairs b hm D k l) =
      b.reject D s := by
  classical
  let S := productSlice b.m b.N k l
  let E := acceptedRankPairs b hm D k l
  have hD : E ⊆ S := filter_subset _ _
  have h := sum_rank b k l hkl (fun X => if X ∉ D then (1 : ℕ) else 0)
  have he : ((b.rank ((k : ℤ)-b.K)).filter (· ∉ D)).card = (S \ E).card := by
    rw [sum_product] at h
    have h' := rankPairRow_density b hm k l hkl D
    have hen := rank_card b hm k l hkl
    have hS : S.card = (b.rank ((k : ℤ)-b.K)).card := by
      simp [S, productSlice, slice, card_product, card_powersetCard, hen]
    have heq : E.card = (b.rank ((k : ℤ)-b.K) ∩ D).card := by
      by_cases hs : S.card = 0
      · have he := card_le_card hD
        have hr := card_le_card (show b.rank ((k : ℤ)-b.K) ∩ D ⊆ b.rank ((k : ℤ)-b.K) from inter_subset_left)
        omega
      have hD := accepted_rank_pair_density b hm D k l hkl
      change density S (· ∈ E) = _ at hD
      rw [density, filter_mem_eq_inter, inter_eq_right.mpr (show E ⊆ S from filter_subset _ _), Split.p, ← hS] at hD
      have hs' : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
      exact_mod_cast ((div_left_inj' hs'.ne').mp hD)
    rw [filter_notMem_eq_sdiff, card_sdiff_of_subset hD, card_sdiff, ← hS, heq, inter_comm]
  unfold density Split.reject
  rw [← hk]
  rw [filter_notMem_eq_sdiff, ← he, filter_notMem_eq_sdiff, rank_card b hm k l hkl]
  simp [S, productSlice, slice, card_product, card_powersetCard]

private theorem uniform_accepted_law {Ω : Type*} [DecidableEq Ω]
    (S E : Finset Ω) (hE : E ⊆ S) (hne : E.Nonempty) :
    IsFiniteLaw S (fun x => if x ∈ E then (E.card : ℝ)⁻¹ else 0) := by
  refine ⟨fun x _ => by dsimp only; split_ifs <;> positivity,?_⟩
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hne.card_ne_zero)]

/-- The quantitative choice of prescribed targets in §22.3(1), from
an accepted row of rank j whose probability exceeds the desired
exponential upper bound. -/
theorem short_rank_target_experiment :
    ∃ (R₀ : ℕ) (C : ℝ), 1 < R₀ ∧ 0 < C ∧
      ∀ (a : Parameters) (b : Split a) (D : Family a.n) (s j C₀ R : ℕ) (c τ : ℝ),
        4000 ≤ a.r → 8*R ≤ a.r → 4000 ≤ C₀ → 16*R ≤ C₀ → C₀*s ≤ j →
        R₀ ≤ R → 1 ≤ s → 4*R*s ≤ b.K → s ≤ b.g →
        (hroom : a.d + b.m ≤ a.n) → b.K ≤ a.d → a.r*b.K ≤ b.m → a.r*b.g ≤ 2*b.N →
        Shifted D → Admissible a D →
        0 < c → 0 < τ → C * ((1 : ℝ)/(4*R) + 3*c / Real.log R) ≤ 1/10000 →
        b.reject D s + 2 * Real.sqrt (120*c) ≤ τ →
        Real.exp (-(c * min ((j : ℝ)/s) a.r)) < b.p D j →
          let h := shortTargetCount a.r s j
          let j' := shortTargetOffset a.r s h
          let hm : b.m ≤ a.n := (Nat.le_add_left b.m a.d).trans hroom
          ∃ X Y : Fin h → RowPair b.m b.N,
            (∀ i, X i ∈ acceptedRankPairs b hm D (b.K+j') (b.g-j') ∧
              Y i ∈ productSlice b.m b.N (b.K+j') (b.g-j')) ∧
            (∀ i u, i ≠ u → PartDisjoint (Y i) (Y u)) ∧
            ∑ i, ((((Y i).1 \ (X i).1).card : ℝ) + (((Y i).2 \ (X i).2).card : ℝ)) ≤ (a.r : ℝ)/2000 ∧
            density ((productSlice b.m b.N (b.K-s) (b.g+s)).filter (PartDisjoint (pairTargetUnion Y)))
              (· ∉ acceptedRankPairs b hm D (b.K-s) (b.g+s)) ≤ 5*τ := by
  classical
  obtain ⟨R₀,C,hR₀,hC,_,hpool⟩ := prescribe_pool
  refine ⟨R₀,2*C,hR₀,by positivity,?_⟩
  intro a b D s j C₀ R c τ hr hrR hC₀ hRC hj hR hs hRs hsg hroom hKd hmK hNg hShift hD hc hτ hSmall hδ hjAccept
  let h := shortTargetCount a.r s j
  let j' := shortTargetOffset a.r s h
  let hm : b.m ≤ a.n := (Nat.le_add_left b.m a.d).trans hroom
  let k := b.K+j'
  let l := b.g-j'
  let k' := b.K-s
  let l' := b.g+s
  let U := b.m / h
  let V := b.N / h
  have hRpos : 0 < R := by omega
  have hR₁ : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hlogs : 0 < Real.log R := Real.log_pos hR₁
  have hj₀ := (Nat.mul_le_mul_right s hC₀).trans hj
  obtain ⟨hh,hhr,hjj',hz₁,hz₂,_⟩ := upper_tail_target_numbers a.r s j hr hs hj₀
  change j' ≤ j at hjj'
  have hcount := short_target_count_small a.r s j C₀ R hr hs hj hC₀ hRC hrR
  have hhr' : h ≤ a.r := by change 1000 * h ≤ a.r at hhr; omega
  have h₀ : 0 < b.p D j := (Real.exp_pos _).trans hjAccept
  have hRank : (b.rank (j : ℤ)).Nonempty := by
    by_contra he
    rw [Split.p,not_nonempty_iff_eq_empty.mp he] at h₀
    simp at h₀
  have hB := rank_bounds hm hKd hRank
  have hjg : j ≤ b.g := by omega
  have hkroom : b.K + j ≤ b.m := by omega
  have hgroom : b.g ≤ b.N := by change b.g ≤ a.n-b.m; unfold Split.g; omega
  have hKroom : k ≤ b.m := by dsimp [k]; omega
  have hlg : j' ≤ b.g := hjj'.trans hjg
  have hdpos : 0 < a.d := by
    have hx := hD.1
    have hd₀ := b.g
    unfold Split.g at hd₀
    have hsg' := hsg
    unfold Split.g at hsg'
    omega
  have htest : b.p D j ≤ b.p D j' :=
    positive_acceptance_antitone b D hShift hD hdpos hroom hKd hgroom hjj' hKroom hlg
  have hptest : 0 < b.p D j' := h₀.trans_le htest
  let S := productSlice b.m b.N k l
  let E := acceptedRankPairs b hm D k l
  have hkl : k+l = a.d := by unfold k l Split.g; unfold Split.g at hlg; omega
  have hE : E ⊆ S := filter_subset _ _
  have hDensity : density S (· ∈ E) = b.p D j' := by
    have he : (k : ℤ) - b.K = (j' : ℤ) := by unfold k; push_cast; ring
    rw [accepted_rank_pair_density b hm D k l hkl, he]
  have hEne : E.Nonempty := by
    by_contra! he
    rw [he] at hDensity
    simp [density] at hDensity
    linarith only [hDensity,hptest]
  let p (X : RowPair b.m b.N) : ℝ := if X ∈ E then (E.card : ℝ)⁻¹ else 0
  have hp := uniform_accepted_law S E hE hEne
  have hpCost : cost S p = -Real.log (b.p D j') := by
    rw [cost_uniform_event hE hEne]
    have he : density S (· ∈ E) = (E.card : ℝ) / S.card := by
      unfold density
      rw [filter_mem_eq_inter, inter_eq_right.mpr hE]
    rw [← he,hDensity]
  have hCost : cost S p ≤ c * min ((j : ℝ) / s) a.r := by
    rw [hpCost]
    have h := Real.log_le_log (Real.exp_pos _) (hjAccept.le.trans htest)
    rw [Real.log_exp] at h
    linarith only [h]
  have hCostTot := short_target_total_cost a.r s j hr hs hj₀ c (cost S p) hc.le hCost
  have hcapacity : R*k ≤ U ∧ R*l ≤ V := by
    let z := h*j'-(a.r-h)*s
    have hz : z ≤ a.r := by change 1000*z ≤ 3*a.r at hz₂; omega
    have hZ₀ : 0 < z := by change 2*a.r ≤ 1000*z at hz₁; omega
    have he : h*j' = (a.r-h)*s+z := by dsimp [z]; omega
    exact pool_capacity_of_short_targets a.r b.K b.g b.m b.N s h j' z R hh hhr' hRpos hs hRs hcount
      hmK hNg he hz
  have hu : U ≤ b.m := Nat.div_le_self ..
  have hv : V ≤ b.N := Nat.div_le_self ..
  have hK : k ≤ U := (Nat.le_mul_of_pos_left _ hRpos).trans hcapacity.1
  have hL : l ≤ V := (Nat.le_mul_of_pos_left _ hRpos).trans hcapacity.2
  have hPrescribed := hpool b.m b.N k l U V R hR hcapacity.1 hcapacity.2 hu hv p hp
  have hcap₁ : R*(h*k) ≤ b.m := by
    rw [show R*(h*k) = (R*k)*h by ring]
    exact (Nat.le_div_iff_mul_le hh).mp hcapacity.1
  have hcap₂ : R*(h*l) ≤ b.N := by
    rw [show R*(h*l) = (R*l)*h by ring]
    exact (Nat.le_div_iff_mul_le hh).mp hcapacity.2
  have hHalf₁ : 2*(h*k) ≤ b.m := (Nat.mul_le_mul_right _ (show 2 ≤ R by omega)).trans hcap₁
  have hHalf₂ : 2*(h*l) ≤ b.N := (Nat.mul_le_mul_right _ (show 2 ≤ R by omega)).trans hcap₂
  have hRoom₁ : h*k+k' ≤ b.m := by
    have h₂ : 2*b.K ≤ b.m := (Nat.mul_le_mul_right _ (show 2 ≤ a.r by omega)).trans hmK
    have hk' : k' ≤ b.K := Nat.sub_le ..
    omega
  have hRoom₂ : h*l+l' ≤ b.N := by
    have h₂ : 4*b.g ≤ b.N := by
      have hh := (Nat.mul_le_mul_right b.g (show 8 ≤ a.r by omega)).trans hNg
      omega
    change h*l + (b.g+s) ≤ b.N
    omega
  have hCr : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hSmallCount : (h : ℝ) ≤ (a.r : ℝ)/(4*(R : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : (4 : ℝ)*R*h ≤ a.r := by exact_mod_cast hcount
    linarith only [hh]
  have hTotalLost : (h : ℝ)*(2*C*(1 + cost S p / Real.log R)) ≤ (a.r : ℝ)/10000 := by
    have hCr' : (h : ℝ)*cost S p / Real.log R ≤ 3*c*a.r / Real.log R :=
      div_le_div_of_nonneg_right hCostTot hlogs.le
    have he := mul_le_mul_of_nonneg_left (add_le_add hSmallCount hCr') (show 0 ≤ 2*C by positivity)
    have hs := mul_le_mul_of_nonneg_right hSmall hCr.le
    calc
      _ = 2*C*((h : ℝ) + (h : ℝ)*cost S p / Real.log R) := by ring
      _ ≤ _ := he
      _ = (2*C*((1 : ℝ)/(4*R) + 3*c/Real.log R))*a.r := by ring
      _ ≤ _ := by simpa only [div_mul_eq_mul_div, one_mul] using hs
  have hBudget : (h : ℝ)*(5*cost S p) ≤ 15*c*a.r := by linarith only [hCostTot]
  have hδ' : density (productSlice b.m b.N k' l') (· ∉ acceptedRankPairs b hm D k' l') +
      2 * Real.sqrt (max ((k' : ℝ) / (b.m-h*k : ℕ)) ((l' : ℝ) / (b.N-h*l : ℕ)) *
        (15*c*a.r)) ≤ τ := by
    have hsK : s ≤ b.K := by
      have he : 1 * s ≤ 4*R*s := Nat.mul_le_mul_right _ (by omega)
      simpa using he.trans hRs
    rw [rejected_rank_pair_density b hm D k' l' s (by unfold k' l' Split.g; omega) (by unfold k'; omega)]
    have hkNat : a.r*k' ≤ 2*(b.m-h*k) := by
      calc
        _ ≤ a.r*b.K := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ ≤ b.m := hmK
        _ ≤ _ := by omega
    have hlNat : a.r*l' ≤ 8*(b.N-h*l) := by
      have hh : a.r*l' ≤ 2*(a.r*b.g) := by
        change a.r*(b.g+s) ≤ _
        calc
          _ ≤ a.r*(b.g+b.g) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hsg _)
          _ = _ := by ring
      have hh' : a.r*l' ≤ 4*b.N := hh.trans (by omega)
      omega
    have hkR : (a.r : ℝ)*k' ≤ 2*((b.m-h*k : ℕ) : ℝ) := by exact_mod_cast hkNat
    have hlR : (a.r : ℝ)*l' ≤ 8*((b.N-h*l : ℕ) : ℝ) := by exact_mod_cast hlNat
    have hkBound : (k' : ℝ)/(b.m-h*k : ℕ) ≤ 8/(a.r : ℝ) := by
      by_cases he : b.m-h*k = 0
      · simp only [he, Nat.cast_zero, div_zero]
        positivity
      have hpos : (0 : ℝ) < ((b.m-h*k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      apply (div_le_div_iff₀ hpos hCr).mpr
      nlinarith only [hkR,hpos.le]
    have hlBound : (l' : ℝ)/(b.N-h*l : ℕ) ≤ 8/(a.r : ℝ) := by
      by_cases he : b.N-h*l = 0
      · simp only [he, Nat.cast_zero, div_zero]
        positivity
      have hpos : (0 : ℝ) < ((b.N-h*l : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      apply (div_le_div_iff₀ hpos hCr).mpr
      simpa only [mul_comm (l' : ℝ)] using hlR
    have hfactor := mul_le_mul_of_nonneg_right (max_le hkBound hlBound)
      (show 0 ≤ 15*c*(a.r : ℝ) by positivity)
    have he : 8/(a.r : ℝ)*(15*c*a.r) = 120*c := by field_simp; ring
    rw [he] at hfactor
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfactor)
      (show (0 : ℝ) ≤ 2 by norm_num)) _).trans hδ
  obtain ⟨X,Y,hXY,hDis,hLoss,hMiss⟩ :=
    prescribed_short_target_witness b hm h k l U V k' l' hK hL (by simpa [U, Nat.mul_comm] using Nat.div_mul_le_self b.m h) (by simpa [V, Nat.mul_comm] using Nat.div_mul_le_self b.N h) hh p R (2*C) hPrescribed
      hRoom₁ hRoom₂ (acceptedRankPairs b hm D k' l') a.r τ (15*c*a.r) hCr hτ hTotalLost hBudget hδ'
  refine ⟨X,Y, ?_,hDis,hLoss,hMiss⟩
  intro i
  have h := (hXY i).2.2
  have he : X i ∈ E := by
    by_contra hne
    simp [p,hne] at h
  exact ⟨he,(hXY i).2.1⟩

end WindowRanks
