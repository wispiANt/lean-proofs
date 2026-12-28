module

public import Joined.RankWindowNumerics
public import Joined.ShiftedCloseness
public import Joined.Window.RankTail

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

private theorem missing_density_cut {a : Parameters} (v : Split a) (D : Family a.n) :
    v.lowerMissing D 0 = (((splitBlock v \ D).card : ℝ) / (slice a.n a.d).card) := by
  unfold Split.lowerMissing density
  simp only [Nat.cast_zero, neg_zero]
  have he : ((slice a.n a.d).filter fun X => X ∉ D ∧ v.offset X ≤ (0 : ℤ)) =
      (splitBlock v \ D) := by
    ext X
    simp [splitBlock]
    tauto
  rw [he]

private theorem rank_mass_sum_le {a : Parameters} (v : Split a) (η : ℝ)
    (H : RankWindowNumbers v η) (he : 0 < v.ell) (he₁ : v.ell ≤ 1) :
    v.lowerMissing ∅ 0 ≤ 2 * v.W 0 / v.ell := by
  have hK₀ : (0 : ℝ) < v.K := by exact_mod_cast H.K_large.trans_lt' (by decide : 0 < 8)
  have hg₀ : (0 : ℝ) < v.g := by exact_mod_cast H.g_large.trans_lt' (by decide : 0 < 8)
  have hr₀ : (v.rank 0).Nonempty := by
    have hk : (v.K : ℝ) ≤ v.m := by linarith only [H.inside_gap,hK₀]
    have hg : (v.g : ℝ) ≤ v.N := by linarith only [H.outside_gap,hg₀]
    exact rank_nonempty_of_bounds H.width_le H.count_le (by omega)
      (by exact_mod_cast hk) (by omega) (by simpa using (show (v.g : ℤ) ≤ v.N by exact_mod_cast hg))
  have hstep := negative_rank_decay v H.width_le H.count_le hr₀
    hK₀ (hK₀.trans_le H.inside_gap) hg₀ (hg₀.trans_le H.outside_gap)
  rw [lowerMissing_eq_sum_rank_mass]
  let x := Real.exp (-v.ell)
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hgap : v.ell / 2 ≤ 1 - x := by
    have hExp : 1 + v.ell ≤ Real.exp v.ell := by linarith only [Real.add_one_le_exp v.ell]
    have hExp' : x ≤ 1 / (1 + v.ell) := by
      unfold x
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hExp
    have hmid : 1 / (1 + v.ell) ≤ 1 - v.ell / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + v.ell)).mpr
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    linarith only [hExp', hmid]
  have hgeom : (∑ l ∈ range (v.K + 1), x^l) ≤ 2 / v.ell := by
    have H₁ := geom_sum_mul_neg x (v.K + 1)
    have H₂ : 0 ≤ ∑ l ∈ range (v.K + 1), x^l := by positivity
    apply (le_div_iff₀ he).mpr
    have hh := mul_le_mul_of_nonneg_left hgap H₂
    nlinarith only [H₁, hh, pow_nonneg hx.le (v.K + 1)]
  have hI : Icc 0 v.K = range (v.K + 1) := by ext l; simp
  rw [hI]
  calc
    _ ≤ ∑ l ∈ range (v.K + 1), v.W 0 * x^l := by
      apply sum_le_sum
      intro l _
      have hrej : v.reject ∅ l ≤ 1 := by
        unfold Split.reject
        exact div_le_one_of_le₀ (by simp) (by positivity)
      have hw : 0 ≤ v.W (-(l : ℤ)) := by unfold Split.W; positivity
      have hw₀ : 0 ≤ v.W 0 := by unfold Split.W; positivity
      have hl : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
        cases l with
        | zero => simp
        | succ n =>
          push_cast
          ring_nf
          positivity
      calc
        _ ≤ v.W (-(l : ℤ)) * 1 := mul_le_mul_of_nonneg_left hrej hw
        _ ≤ _ := by
          rw [mul_one]
          refine (hstep l).trans (mul_le_mul_of_nonneg_left ?_ hw₀)
          unfold x
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hn : 0 ≤ ((l : ℝ) * ((l : ℝ) - 1)) / (2 * v.K) :=
            div_nonneg hl (by positivity)
          nlinarith only [hn]
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ v.W 0 * (2 / v.ell) := mul_le_mul_of_nonneg_left hgeom (by unfold Split.W; positivity)
        _ = _ := by ring

private theorem acceptance_rejection_sum {a : Parameters} (v : Split a) (D : Family a.n)
    (l : ℕ) (hW : 0 < v.W (-(l : ℤ))) :
    v.p D (-(l : ℤ)) + v.reject D l = 1 := by
  have hr : (0 : ℝ) < (v.rank (-(l : ℤ))).card := by
    by_contra! hn
    have hzero := le_antisymm hn (Nat.cast_nonneg (α := ℝ) _)
    unfold Split.W at hW
    rw [hzero, zero_div] at hW
    exact lt_irrefl _ hW
  unfold Split.p Split.reject
  rw [← add_div, div_eq_one_iff_eq hr.ne']
  exact_mod_cast (by
    have := card_sdiff_add_card_inter (v.rank (-(l : ℤ))) D
    omega : ((v.rank (-(l : ℤ))) ∩ D).card + ((v.rank (-(l : ℤ))) \ D).card =
      (v.rank (-(l : ℤ))).card)

set_option maxHeartbeats 1000000 in
/-- A small average deficit in the shifted block yields a dense rank
near the cut once the negative band contains at least ε/(4 ell) ranks
whose weights are at least exp(-1) times the central weight. -/
theorem dense_negative_rank_of_band {a : Parameters} (v : Split a) (D : Family a.n)
    (η ε : ℝ) (hε : 0 < ε) (H : RankWindowNumbers v η)
    (hell : 0 < v.ell) (hell₁ : v.ell ≤ 1) (hW₀ : 0 < v.W 0)
    (L : ℕ) (hL : L ≤ v.K) (hsize : ε / (4 * v.ell) ≤ (L : ℝ) + 1)
    (hband : ∀ l ≤ L, v.W 0 ≤ v.W (-(l : ℤ)) * Real.exp 1)
    (hclose : (((splitBlock v \ D).card : ℝ) ≤
      (ε^2 / (16 * Real.exp 1)) * (splitBlock v).card)) :
    ∃ l ≤ L, 1 - ε ≤ v.p D (-(l : ℤ)) := by
  classical
  by_contra! Hfail
  have hMissing : v.lowerMissing D 0 ≤
      (ε^2 / (16 * Real.exp 1)) * v.lowerMissing ∅ 0 := by
    rw [missing_density_cut, missing_density_cut, sdiff_empty, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hclose (by positivity)
  have hUp := hMissing.trans ((mul_le_mul_of_nonneg_left
    (rank_mass_sum_le v η H hell hell₁) (by positivity)))
  have hLower : ∀ l ≤ L, (v.W 0 / Real.exp 1) * ε ≤ v.W (-(l : ℤ)) * v.reject D l := by
    intro l hl
    have hw := (div_le_iff₀ (Real.exp_pos 1)).mpr (hband l hl)
    have hpos : 0 < v.W (-(l : ℤ)) := (div_pos hW₀ (Real.exp_pos _)).trans_le hw
    have hp := acceptance_rejection_sum v D l hpos
    have hrej : ε ≤ v.reject D l := by linarith only [hp, Hfail l hl]
    exact mul_le_mul hw hrej hε.le (by positivity)
  have hsum : (((L : ℝ) + 1) * ((v.W 0 / Real.exp 1) * ε)) ≤ v.lowerMissing D 0 := by
    rw [lowerMissing_eq_sum_rank_mass]
    calc
      _ = ∑ _l ∈ Icc 0 L, (v.W 0 / Real.exp 1) * ε := by
        have hI : Icc 0 L = range (L + 1) := by ext l; simp
        rw [hI, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ l ∈ Icc 0 L, v.W (-(l : ℤ)) * v.reject D l :=
        sum_le_sum fun l hl => hLower l (mem_Icc.mp hl).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun l hl => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hl).2.trans hL⟩)
        (by intro l _ _; unfold Split.W Split.reject; positivity)
  have hconst := mul_le_mul_of_nonneg_right hsize
    (mul_nonneg (div_nonneg hW₀.le (Real.exp_pos 1).le) hε.le)
  have hfinal := hconst.trans (hsum.trans hUp)
  have hh : 0 < ε^2 * v.W 0 := mul_pos (pow_pos hε _) hW₀
  have hex := Real.exp_pos (1 : ℝ)
  field_simp [hell.ne', hex.ne'] at hfinal
  nlinarith only [hfinal, hh]


set_option maxHeartbeats 1200000 in
private theorem dense_negative_rank_eventually (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r))
    (hstrong : Tendsto (fun i =>
      (shiftedSplit (s.params i) (K i) (b i)).ell * (shiftedSplit (s.params i) (K i) (b i)).P)
        atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let v := shiftedSplit (s.params i) (K i) (b i)
      ∃ l ≤ K i, (l : ℝ) * v.ell ≤ ε ∧ 1 - ε ≤ v.p (s.family i) (-(l : ℤ)) := by
  let η := min 1 c₁
  have hη : η ∈ Set.Ioc 0 1 := ⟨lt_min (by norm_num) hc₁, min_le_left _ _⟩
  let ε' := min ε 1
  have he' : 0 < ε' := lt_min hε (by norm_num)
  have he₁ : ε' ≤ 1 := min_le_right _ _
  let B := 64 / η + 1
  have hB : 1 ≤ B := by unfold B; linarith only [show 0 ≤ 64 / η by positivity]
  have hlarge := (tendsto_atTop.mp hstrong) B
  have hellI := shifted_ell_small c₁ hc₁ s K b h hb 1 (by norm_num)
  have hND := rank_window_numbers c₁ hc₁ s K b h hb
  have hCL := shifted_block_missing_small c₁ hc₁ s K b h hb
    (ε'^2 / (16 * Real.exp 1)) (by positivity)
  filter_upwards [hlarge, hellI, hND, hCL] with i Hstrong HE H HC
  dsimp only
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  let d : ℝ := min (v.K : ℝ) v.g
  change B ≤ v.ell * v.P at Hstrong
  change 0 ≤ v.ell ∧ v.ell ≤ 1 at HE
  have hell : 0 < v.ell := by
    by_contra! hn
    have heq := le_antisymm hn HE.1
    rw [heq, zero_mul] at Hstrong
    linarith only [Hstrong, hB]
  have hK : (0 : ℝ) < v.K := by exact_mod_cast H.K_large.trans_lt' (by decide : 0 < 8)
  have hG : (0 : ℝ) < v.g := by exact_mod_cast H.g_large.trans_lt' (by decide : 0 < 8)
  have hd : 0 < d := lt_min hK hG
  have hde : η * v.K ≤ d :=
    le_min (by simpa using mul_le_mul_of_nonneg_right hη.2 hK.le) H.relative_g
  have hKK : 64 / η ≤ (v.K : ℝ) * v.ell^2 := by
    have hp : v.P^2 = (v.K : ℝ) := Real.sq_sqrt hK.le
    have hB' : 64 / η ≤ (v.ell * v.P)^2 := by
      have hm := mul_le_mul_of_nonneg_left (hB.trans Hstrong) (show 0 ≤ v.ell * v.P from mul_nonneg hell.le (Real.sqrt_nonneg _))
      unfold B at Hstrong
      nlinarith only [hm, Hstrong]
    rwa [mul_pow, hp, mul_comm] at hB'
  have hda : 64 ≤ d * v.ell^2 := by
    calc
      _ ≤ (η * (v.K : ℝ)) * v.ell^2 := by
        have hh := (div_le_iff₀ hη.1).mp hKK
        linarith only [hh, show η * (v.K : ℝ) * v.ell^2 = ((v.K : ℝ) * v.ell^2) * η by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hde (sq_nonneg _)
  let L := ⌊ε' / (4 * v.ell)⌋₊
  have hLr : (L : ℝ) ≤ ε' / (4 * v.ell) := Nat.floor_le (by positivity)
  have hLr' : ε' / (4 * v.ell) ≤ (L : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hLscale : (L : ℝ) * v.ell ≤ ε' / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * v.ell)).mp hLr
    linarith only [hh, show (L : ℝ) * (4 * v.ell) = 4 * ((L : ℝ) * v.ell) by ring]
  have hLd : (L : ℝ) + 1 ≤ d / 2 := by
    have hsum : ((L : ℝ) + 1) * v.ell ≤ 2 := by linarith only [hLscale, HE.2, he₁]
    have htemp : ((L : ℝ) + 1) * v.ell^2 ≤ 2 := by
      have ht := mul_le_mul_of_nonneg_right hsum hell.le
      nlinarith only [ht, HE.2]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hell)
    linarith only [htemp, hda, show (d / 2) * v.ell^2 = (d * v.ell^2) / 2 by ring]
  have hL : L ≤ v.K := by
    have hh : (L : ℝ) ≤ v.K := by linarith only [hLd, min_le_left (v.K : ℝ) (v.g : ℝ), hK]
    exact_mod_cast hh
  have hW₀ : 0 < v.W 0 := by
    have hk : (v.K : ℝ) ≤ v.m := by linarith only [H.inside_gap, hK]
    have hg : (v.g : ℝ) ≤ v.N := by linarith only [H.outside_gap, hG]
    apply rank_weight_pos
    exact rank_nonempty_of_bounds H.width_le H.count_le (by omega)
      (by exact_mod_cast hk) (by omega) (by simpa using (show (v.g : ℤ) ≤ v.N by exact_mod_cast hg))
  have hband (l : ℕ) (hl : l ≤ L) : v.W 0 ≤ v.W (-(l : ℤ)) * Real.exp 1 := by
    have hlr : (l : ℝ) ≤ L := by exact_mod_cast hl
    have hll : (l : ℝ) * v.ell ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hlr hell.le).trans (by linarith only [hLscale, he₁])
    have hquad : 8 * ((l : ℝ) + (l : ℝ)^2) / d ≤ 3 / 4 := by
      have hl₀ : (0 : ℝ) ≤ l := by positivity
      have h₁ : (l : ℝ) * v.ell^2 ≤ 1 / 4 := by
        nlinarith only [mul_le_mul_of_nonneg_right hll hell.le, HE.2]
      have h₂ : (l : ℝ)^2 * v.ell^2 ≤ 1 / 16 := by
        nlinarith only [pow_le_pow_left₀ (mul_nonneg hl₀ hell.le) hll 2]
      apply (div_le_iff₀ hd).mpr
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hell)
      nlinarith only [h₁, h₂, hda,
        show (3 / 4 : ℝ) * d * v.ell^2 = (3 / 4) * (d * v.ell^2) by ring,
        show 8 * ((l : ℝ) + (l : ℝ)^2) * v.ell^2 =
          8 * ((l : ℝ) * v.ell^2) + 8 * ((l : ℝ)^2 * v.ell^2) by ring]
    have hn := rank_negative_log_envelope v H.width_le H.count_le d l hd
      ((min_le_left _ _).trans H.inside_gap) (min_le_left _ _) (min_le_right _ _)
      ((min_le_right _ _).trans H.outside_gap) (by linarith only [hlr, hLd])
    refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold Split.W; positivity))
    linarith only [hll, hquad]
  obtain ⟨l, hl, hpd⟩ := dense_negative_rank_of_band v (s.family i) η ε'
    he' H hell HE.2 hW₀ L hL hLr' hband HC
  have hlr : (l : ℝ) ≤ L := by exact_mod_cast hl
  refine ⟨l, hl.trans hL, (mul_le_mul_of_nonneg_right hlr hell.le).trans ?_, ?_⟩
  · have hh : ε' ≤ ε := min_le_left _ _
    linarith only [hLscale, hh, he']
  · have hh : ε' ≤ ε := min_le_left _ _
    linarith only [hpd, hh]

/-- Relative closeness supplies the dense partner rank in the
strong-drift regime. The rank can be chosen once per index by
minimizing the larger of the rejection density and the scaled depth. -/
theorem strong_drift_dense_negative_rank (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r))
    (hstrong : Tendsto (fun i =>
      (shiftedSplit (s.params i) (K i) (b i)).ell * (shiftedSplit (s.params i) (K i) (b i)).P)
        atTop atTop) :
    let v i := shiftedSplit (s.params i) (K i) (b i)
    ∃ s' : ℕ → ℕ,
      Tendsto (fun i => (v i).p (s.family i) (-(s' i : ℤ))) atTop (𝓝 1) ∧
      Tendsto (fun i => (s' i : ℝ) * (v i).ell) atTop (𝓝 0) := by
  classical
  let v i := shiftedSplit (s.params i) (K i) (b i)
  let f (i l : ℕ) := max ((l : ℝ) * (v i).ell) (1 - (v i).p (s.family i) (-(l : ℤ)))
  have hmin (i : ℕ) : ∃ l ∈ range (K i + 1), ∀ j ∈ range (K i + 1), f i l ≤ f i j :=
    exists_min_image _ _ ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  choose s' _ hopt using hmin
  have hbound (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, f i (s' i) ≤ ε := by
    filter_upwards [dense_negative_rank_eventually c₁ hc₁ s K b h hb hstrong ε he] with i H
    obtain ⟨l, hl, h₁, h₂⟩ := H
    exact (hopt i l (mem_range.mpr (by omega))).trans (max_le h₁ (by linarith only [h₂]))
  have hpUpper (i : ℕ) : (v i).p (s.family i) (-(s' i : ℤ)) ≤ 1 := by
    unfold Split.p
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (by positivity)
  refine ⟨s', tendsto_order.mpr ⟨?_, ?_⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro y hy
    have hf := hbound ((1 - y) / 2) (by linarith only [hy])
    filter_upwards [hf] with i Hi
    exact lt_of_lt_of_le (by linarith only [hy] : y < 1 - (1 - y) / 2)
      (by linarith only [(le_max_right (↑(s' i) * (v i).ell) (1 - (v i).p (s.family i) (-(s' i : ℤ)))).trans Hi])
  · intro y hy
    exact Eventually.of_forall (fun i => (hpUpper i).trans_lt hy)
  · intro y hy
    filter_upwards [shifted_ell_small c₁ hc₁ s K b h hb 1 (by norm_num)] with i Hi
    exact hy.trans_le (mul_nonneg (Nat.cast_nonneg _) Hi.1)
  · intro y hy
    filter_upwards [hbound (y / 2) (by positivity)] with i Hi
    exact ((le_max_left _ _).trans Hi).trans_lt (by linarith only [hy])

end WindowRanks
