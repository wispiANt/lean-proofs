module

public import Joined.DenseBoundaryMove
public import Joined.RankOneLinkTransfer

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 950000 in
open Classical in
theorem dense_rank_one_inside_links (c₁ ε : ℝ) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hεhalf : ε ≤ 1/2) (s : Sequence) (K : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hp : Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1)) :
    let moved i := (badOutside (Split.pure (s.params i) (K i)) (s.family i) ε).card
    ∀ᶠ i in atTop, let b := shiftedSplit (s.params i) (K i) (moved i)
      0 < moved i → ∀ x : Fin (s.params i).n, x.val < b.m →
        rankLink b (s.family i) 1 x ≤ 2*ε := by
  classical
  intro moved
  have hmove : LittleO (fun i => (moved i : ℝ)) (fun i => (s.params i).r) :=
    bad_outside_count_small c₁ hc₁ s K h hp ε hεhalf
  have hR : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.2.1
  have hD := (tendsto_atTop.mp hR) (2/ε)
  filter_upwards [h.1,shifted_rank_populations c₁ hc₁ s K moved h hmove,
    rank_window_numbers c₁ hc₁ s K moved h hmove,hmove (ε/12) (by positivity),hD]
    with i hBase hPop hNum hMove hRich
  dsimp only
  intro hM x hx
  let a := s.params i
  let u := moved i
  let m := width a (K i)
  let v := shiftedSplit a (K i) u
  let w := Split.pure a (K i)
  let D := s.family i
  change x.val < m+u at hx
  change 0 < u at hM
  have hm : m+u ≤ a.n := hNum.width_le
  have hK : 0 < K i := Nat.lt_of_lt_of_le (by decide) hNum.K_large
  have hg : 0 < v.g := Nat.lt_of_lt_of_le (by decide) hNum.g_large
  obtain ⟨_,_,_,hr,_,hNG⟩ := hPop
  change 100 ≤ a.r at hr
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hM₀ : (a.r : ℝ)*K i ≤ m := by exact_mod_cast (show a.r*K i ≤ m by dsimp [m,width]; omega)
  have hm₂ : 1 < m := by
    have HH : a.r * K i ≤ m := by exact_mod_cast hM₀
    have HH' := (Nat.le_mul_of_pos_right a.r hK).trans HH
    omega
  have hwN : v.N ≤ w.N := by change a.n-(m+u) ≤ a.n-m; omega
  have hg₁ : (1 : ℝ) ≤ v.g := by exact_mod_cast hg
  have hW₂ : 1 < a.n-m := by
    have H := hNum.outside_gap
    change (v.g : ℝ) ≤ (v.N : ℝ)-v.g at H
    have hvg := hNum.g_large
    change 8 ≤ v.g at hvg
    have H' : 2*v.g ≤ v.N := by exact_mod_cast (show 2*(v.g : ℝ) ≤ v.N by linarith only [H])
    change v.N ≤ a.n-m at hwN
    omega
  let y : Fin a.n := if x.val < m then ⟨m,by omega⟩ else x
  have hy : m ≤ y.val := by
    by_cases H : x.val < m
    · simp [y,H]
    · simpa [y,H] using not_lt.mp H
  have hy' : y.val < m+u := by
    by_cases H : x.val < m
    · simpa [y,H] using (Nat.lt_add_of_pos_right hM : m < m+u)
    · simpa [y,H] using hx
  have hxy : x = y ∨ x.val < m := by
    dsimp [y]
    split_ifs with hh
    · exact Or.inr hh
    · exact Or.inl rfl
  have hDshift : Shifted D := hBase.2.2.2.2.1
  have hOld : rankLink w D 0 y < ε := by
    have H := bad_outside_initial_segment w D hDshift (show w.m ≤ a.n by change m ≤ a.n; omega) ε
    dsimp only at H
    have hyM : y ∈ initialSegment a.n (w.m+(badOutside w D ε).card) \ initialSegment a.n w.m :=
      mem_sdiff.mpr ⟨mem_initialSegment.mpr hy',fun H => (not_lt.mpr hy) (mem_initialSegment.mp H)⟩
    rw [← H] at hyM
    exact (mem_filter.mp hyM).2
  have H := rank_one_link_transfer m (K i) u D hDshift hm hm₂ hW₂ hg x y hx hy hy' hxy
  dsimp only at H
  change rankLink v D 1 x ≤ rankLink w D 0 y +
    (u : ℝ)*((K i : ℝ)/(v.m-1 : ℕ)+((w.g-1 : ℕ) : ℝ)/(w.N-1 : ℕ))+(K i : ℝ)/w.m at H
  have hRate₁ : (K i : ℝ)/(v.m-1 : ℕ) ≤ 2/(a.r : ℝ) := by
    have hden : 0 < v.m-1 := by change 0 < m+u-1; omega
    apply (div_le_div_iff₀ (by exact_mod_cast hden) hr₀).mpr
    rw [Nat.cast_sub (by change 1 ≤ m+u; omega),Nat.cast_one]
    have hV : (m : ℝ) ≤ v.m := by exact_mod_cast (show m ≤ m+u by omega)
    have hMul : (2 : ℝ) ≤ (a.r : ℝ)*K i := by
      exact_mod_cast ((show 2 ≤ a.r by omega).trans (Nat.le_mul_of_pos_right _ hK))
    linarith only [hM₀,hV,hMul]
  have hRate₂ : ((w.g-1 : ℕ) : ℝ)/(w.N-1 : ℕ) ≤ 4/(a.r : ℝ) := by
    have hn : 0 < w.N-1 := by change 0 < a.n-m-1; omega
    apply (div_le_div_iff₀ (by exact_mod_cast hn) hr₀).mpr
    have h₁ : ((w.g-1 : ℕ) : ℝ)*(a.r : ℝ) ≤ (v.g : ℝ)*a.r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le v.g 1) hr₀.le
    have h₂ : (v.N : ℝ) ≤ w.N := by exact_mod_cast hwN
    change (a.r : ℝ)*v.g ≤ 2*v.N at hNG
    rw [Nat.cast_sub (show 1 ≤ w.N by change 1 ≤ a.n-m; omega),Nat.cast_one]
    have H' : (2 : ℝ) ≤ w.N := by exact_mod_cast hW₂
    linarith only [h₁,h₂,hNG,H']
  have hRate₃ : (K i : ℝ)/w.m ≤ 1/(a.r : ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) hr₀).mpr
    change (K i : ℝ)*a.r ≤ 1*m
    simpa [mul_comm] using hM₀
  have hMove' : (u : ℝ) ≤ ε/12*(a.r : ℝ) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hMove
  have hRates : (u : ℝ)*((K i : ℝ)/(v.m-1 : ℕ)+((w.g-1 : ℕ) : ℝ)/(w.N-1 : ℕ)) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hRate₁ hRate₂) (Nat.cast_nonneg _)).trans ?_
    rw [← add_div,show (2 : ℝ)+4 = 6 by norm_num,← mul_div_assoc]
    apply (div_le_iff₀ hr₀).mpr
    linarith only [hMove']
  have hRate₄ : (K i : ℝ)/w.m ≤ ε/2 := hRate₃.trans ((div_le_iff₀ hr₀).mpr (by
    have HR := (div_le_iff₀ hε).mp hRich
    linarith only [HR]))
  exact H.trans (by linarith only [hOld,hRates,hRate₄])

end WindowRanks
