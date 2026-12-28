module

public import Joined.RankLabelFractions
public import Joined.ShiftedOdds

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

private theorem avoiding_moved_rank_nonempty {a : Parameters} (m K moved k l : ℕ)
    (hm : m + moved ≤ a.n) (hk : k ≤ m) (hl : l ≤ a.n - (m + moved))
    (hd : k+l = a.d) :
    (((⟨m,K⟩ : Split a).rank ((k : ℤ)-K)).filter fun X =>
      Disjoint X (initialSegment a.n (m+moved) \ initialSegment a.n m)).Nonempty := by
  let I := initialSegment a.n m
  let O := (initialSegment a.n (m+moved))ᶜ
  have hI : I.card = m := card_initialSegment (by omega)
  have hO : O.card = a.n - (m+moved) := by
    rw [show O = (initialSegment a.n (m+moved))ᶜ from rfl,card_compl,Fintype.card_fin,card_initialSegment hm]
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show k ≤ I.card by rw [hI]; exact hk)
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr (show l ≤ O.card by rw [hO]; exact hl)
  obtain ⟨ha,hac⟩ := mem_powersetCard.mp hA
  obtain ⟨hb,hbc⟩ := mem_powersetCard.mp hB
  have hIB : I ⊆ initialSegment a.n (m+moved) :=
    fun x hx => mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le (Nat.le_add_right _ _))
  have hdi : Disjoint A B := disjoint_compl_right.mono (ha.trans hIB) hb
  refine ⟨A ∪ B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_slice.mpr ?_,?_⟩,?_⟩⟩
  · rw [card_union_of_disjoint hdi,hac,hbc,hd]
  · have hc : (A ∪ B) ∩ I = A := by
      rw [union_inter_distrib_right, inter_eq_left.mpr ha,
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono hb hIB), union_empty]
    change (((A ∪ B) ∩ I).card : ℤ)-K = _
    rw [hc,hac]
  · apply disjoint_left.mpr
    intro x hx hZ
    rcases mem_union.mp hx with hx | hx
    · exact (mem_sdiff.mp hZ).2 (ha hx)
    · exact (mem_compl.mp (hb hx)) ((mem_sdiff.mp hZ).1)

private theorem reject_eq_p_complement {a : Parameters} (b : Split a) (D : Family a.n) (s : ℕ) :
    b.reject D s = b.p Dᶜ (-(s : ℤ)) := by
  simp [Split.reject,Split.p,sdiff_eq_inter_compl]

/-- Moving o(r) labels preserves the pure transition's rejection bound,
with any fixed slack in the original density threshold. -/
theorem shifted_transition_rejection (c₁ δ ε : ℝ) (hc₁ : 0 < c₁)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (s : Sequence) (K B : ℕ → ℕ) (h : TailSetting s K c₁ δ)
    (hB : LittleO (fun i => (B i : ℝ)) (fun i => (s.params i).r)) :
    ∀ᶠ i in atTop,
      let p := Split.pure (s.params i) (K i)
      let v := shiftedSplit (s.params i) (K i) (B i)
      v.reject (s.family i) (p.transition (s.family i) δ) ≤ δ + ε := by
  have hBoundary := boundary_of_tail_setting s K h
  have hshort := short_width_scale_small h.1 h.2.2.1 hc₁ hδ.1 h.2.2.2.2.1 rank_ratios h.2.2.2.1
  have hscale := (short_width_scales h.1 h.2.2.1 hc₁ h.2.2.2.2.1 rank_ratios).2
  have hKP := h.2.2.2.2.1.1
  have hrelg := h.2.2.2.2.1.2.1
  let J := max 4 (4/c₁^2)
  obtain ⟨N,hN⟩ := exists_nat_gt J
  filter_upwards [shifted_rank_populations c₁ hc₁ s K B hBoundary hB,
    (tendsto_order.mp hshort).2 1 (by norm_num), hscale, hrelg, (tendsto_atTop.mp hKP) N,
    hB (ε/5) (by positivity)] with i H HS HH HG HK HB
  let a := s.params i
  let p := Split.pure a (K i)
  let v := shiftedSplit a (K i) (B i)
  let w := p.transition (s.family i) δ
  have hRoom : a.d + v.m ≤ a.n := H.2.1
  have hKd : K i ≤ a.d := H.2.2.1
  have hR := (show (0 : ℝ) < 100 by norm_num).trans_le (show (100 : ℝ) ≤ a.r by exact_mod_cast H.2.2.2.1)
  have hvg' : v.g = a.d - K i := rfl
  have hmv : v.m = p.m + B i := rfl
  have hK1 : (4 : ℝ) ≤ K i := (le_max_left _ _).trans (hN.le.trans (by exact_mod_cast HK))
  have hP : 0 < p.P := Real.sqrt_pos.2 ((by norm_num : (0 : ℝ) < 4).trans_le hK1)
  have hP2 : p.P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have h₀ : 1 / p.P ≤ p.H := by unfold Split.H; linarith only [HH.2.2.le]
  have hwP : (w : ℝ) ≤ p.P := by
    apply (div_le_one hP).mp
    rw [div_eq_mul_inv, ← one_div]
    have HH' := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) w)
    change (w : ℝ)*p.H < 1 at HS
    exact HH'.trans HS.le
  have hKreal : (N : ℝ) ≤ K i := by exact_mod_cast HK
  have hP₁ : 1 ≤ p.P := by
    have h₄ : (4 : ℝ) ≤ K i := (le_max_left _ _).trans (hN.le.trans hKreal)
    nlinarith only [hP2,hP.le,h₄]
  have hgP : p.P ≤ p.g := by
    have h₄ : 4/c₁^2 ≤ (K i : ℝ) := (le_max_right _ _).trans (hN.le.trans hKreal)
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < c₁^2)).mp h₄
    have hp : (0 : ℝ) ≤ c₁*p.P := by positivity
    have h₁ : 1 ≤ c₁*p.P := by
      nlinarith only [hh, congrArg (fun x : ℝ => c₁^2 * x) hP2,hp]
    have ht := mul_le_mul_of_nonneg_left h₁ hP.le
    calc
      _ ≤ c₁ * (K i : ℝ) := by nlinarith only [ht,congrArg (fun x : ℝ => c₁*x) hP2]
      _ ≤ _ := HG
  have hwK : w ≤ K i := by
    have h := mul_le_mul_of_nonneg_left hP₁ hP.le
    have he : p.P ≤ K i := by nlinarith only [hP2,h]
    exact_mod_cast hwP.trans he
  have hwg : w ≤ v.g := by exact_mod_cast hwP.trans hgP
  let k := K i - w
  let l := v.g + w
  have hkl : k+l = a.d := by
    unfold k l
    rw [hvg']
    omega
  have hKp : a.r * K i ≤ p.m := by change a.r*K i ≤ width a (K i); unfold width; omega
  have hKv : a.r * K i ≤ v.m := hKp.trans (Nat.le_add_right _ _)
  have hm : v.m ≤ a.n := (Nat.le_add_left _ _).trans hRoom
  have hm' : p.m < a.n := by
    have hd : 0 < a.d := H.1
    omega
  have hvg : l ≤ v.N := by
    change v.g+w ≤ a.n-v.m
    rw [hvg']
    omega
  have hkI : k ≤ p.m := by
    have hh := Nat.le_mul_of_pos_left (K i) (show 0 < a.r by exact_mod_cast hR)
    exact (Nat.sub_le ..).trans (hh.trans hKp)
  have hne := avoiding_moved_rank_nonempty p.m (K i) (B i) k l hm hkI hvg hkl
  have he : (k : ℤ) - K i = -(w : ℤ) := by unfold k; omega
  have hvPos : 0 < p.m + B i := by
    have hkpos : 0 < K i := by exact_mod_cast (Real.sqrt_pos.1 hP)
    have hh : 0 < a.r * K i := Nat.mul_pos (by exact_mod_cast hR) hkpos
    exact hh.trans_le hKv
  have htv := rank_density_move_error p.m (K i) (B i) k l hm hvPos hm' hkl (s.family i)ᶜ hne
  rw [he] at htv
  have htv' : |p.reject (s.family i) w - v.reject (s.family i) w| ≤
      (B i : ℝ) * ((l : ℝ) / (p.N : ℕ) + (k : ℝ) / v.m) := by
    rw [reject_eq_p_complement, reject_eq_p_complement]
    change |p.p (s.family i)ᶜ (-(w : ℤ)) - v.p (s.family i)ᶜ (-(w : ℤ))| ≤ _
    have hpN : p.N = a.n - p.m := rfl
    rw [hpN, hmv]
    simpa only [p, v, shiftedSplit, Split.pure, Split.N, a, Nat.cast_add] using htv
  have hRateI : (k : ℝ)/v.m ≤ 1/(a.r : ℝ) := by
    have hvM : (0 : ℝ) < v.m := by exact_mod_cast hvPos
    apply (div_le_div_iff₀ hvM hR).mpr
    have hh : a.r*k ≤ v.m := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hKv
    simpa [mul_comm] using (show (a.r : ℝ)*k ≤ v.m by exact_mod_cast hh)
  have hRateO : (l : ℝ)/p.N ≤ 4/(a.r : ℝ) := by
    have hNp : (0 : ℝ) < p.N := by
      change (0 : ℝ) < ((a.n-p.m : ℕ) : ℝ)
      exact_mod_cast Nat.sub_pos_of_lt hm'
    apply (div_le_div_iff₀ hNp hR).mpr
    have hg := H.2.2.2.2.2
    change (a.r : ℝ)*v.g ≤ 2*v.N at hg
    have hl : l ≤ 2*v.g := by unfold l; omega
    have hl' : (l : ℝ) ≤ 2*v.g := by exact_mod_cast hl
    have hn : v.N ≤ p.N := Nat.sub_le_sub_left (Nat.le_add_right _ _) _
    have hn' : (v.N : ℝ) ≤ p.N := by exact_mod_cast hn
    have ht := mul_le_mul_of_nonneg_left hl' hR.le
    nlinarith only [ht,hg,hn']
  have hB' : (B i : ℝ) ≤ (ε/5)*(a.r : ℝ) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HB
  have hCost : (B i : ℝ) * ((l : ℝ)/p.N + (k : ℝ)/v.m) ≤ ε := by
    have he : (l : ℝ)/p.N + (k : ℝ)/v.m ≤ 5/(a.r : ℝ) := by
      have h := add_le_add hRateO hRateI
      rwa [← add_div, show (4 : ℝ)+1 = 5 by norm_num] at h
    calc
      _ ≤ (B i : ℝ)* (5/(a.r : ℝ)) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
      _ ≤ (ε/5)*a.r*(5/(a.r : ℝ)) := mul_le_mul_of_nonneg_right hB' (by positivity)
      _ = _ := by field_simp
  have h := (abs_le.mp (htv'.trans hCost)).1
  have hPure := (transition_spec p (s.family i) hδ.1.le).2.1
  change v.reject (s.family i) w ≤ δ+ε
  linarith only [h,hPure]

end WindowRanks
