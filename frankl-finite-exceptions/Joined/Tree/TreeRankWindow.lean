module

public import Joined.Tree.ActualClippedTail
public import Joined.Tree.PureTreeMean

@[expose] public section

open Filter Finset Window WindowRanks
open scoped Topology BigOperators

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- On the cutoff-induction window, the pure widths supply the
non-root room and all local size thresholds uniformly. -/
theorem eventual_pure_tree_rank_window (c₁ δ₀ ε : ℝ) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (s : Sequence) (K : ℕ → ℕ) (h : TailSetting s K c₁ δ₀) (q k₀ : ℕ) (hq : 0 < q) :
    let v i := Split.pure (s.params i) (K i)
    ∀ᶠ i in atTop, ∀ k : ℕ, (k : ℝ) ≤ 1/(v i).H → 16*q ≤ k →
      let L := k/(8*q)
      let M := 4*q*L
      q*q ≤ (s.params i).r ∧ 0 < L ∧ 8*M ≤ K i ∧ 8*M ≤ (v i).g ∧
      4*((s.params i).r*(v i).g) ≤ 5*(v i).N ∧
      8000 ≤ K i ∧ k₀ ≤ K i-L ∧ k₀ ≤ (v i).g+L ∧
      (2+(M : ℝ)+L)/(K i : ℝ) ≤ ε ∧ (M : ℝ)^2/(K i : ℝ) ≤ 1 := by
  intro v
  let γ := min (min (1 : ℝ) c₁) ε
  have hγ : 0 < γ := lt_min (lt_min zero_lt_one hc₁) hε
  have hγ₁ : γ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγc : γ ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hγε : γ ≤ ε := min_le_right _ _
  have hA := h.2.2.2.2.1
  have hbase := h.1
  have hKlimit := hA.1
  have hKg := hA.2.1
  have hαβ := hA.2.2.1
  have hR : ∀ᶠ i in atTop, q*q ≤ (s.params i).r :=
    hbase.2.1.eventually_ge_atTop (q*q)
  have hbig : ∀ᶠ i in atTop, ⌈max (8000 : ℝ) (max (2*k₀/γ) (64/γ^2))⌉₊ ≤ K i :=
    hKlimit.eventually_ge_atTop _
  have hf : ∀ᶠ i in atTop, (v i).α+(v i).β < 1/4 :=
    hαβ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  filter_upwards [eventual_clipped_rank_window c₁ δ₀ hc₁ s K h,hKg,hR,hbig,hf] with i
    ⟨hpop,hℓ,hH,_⟩ hg hr hKi hβ k hk hkq
  let a := s.params i
  let b := v i
  let L := k/(8*q)
  let M := 4*q*L
  have hlim : max (8000 : ℝ) (max (2*k₀/γ) (64/γ^2)) ≤ K i :=
    (Nat.le_ceil _).trans (by exact_mod_cast hKi)
  have hKL : (8000 : ℝ) ≤ K i := (le_max_left _ _).trans hlim
  have hKκ : 2*k₀/γ ≤ (K i : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlim)
  have hKγ : 64/γ^2 ≤ (K i : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlim)
  have hK₀ : (0 : ℝ) < K i := by linarith
  have hP : 0 < b.P := Real.sqrt_pos.mpr hK₀
  have hP2 : b.P^2 = K i := Real.sq_sqrt hK₀.le
  have hPu : 8 ≤ γ*b.P := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hKγ
    rw [← hP2,← mul_pow] at hh
    nlinarith only [hh,mul_pos hγ hP]
  have hδ : 1/b.P ≤ b.H := by
    unfold Split.H
    linarith only [hℓ.le]
  have hkP : (k : ℝ) ≤ b.P := hk.trans (by
    apply (div_le_iff₀ hH).mpr
    have hf := mul_le_mul_of_nonneg_left hδ hP.le
    rw [mul_one_div_cancel hP.ne'] at hf
    exact hf)
  have hM : 2*M ≤ k := by
    have he := Nat.div_mul_le_self k (8*q)
    dsimp only [M,L]
    rw [← mul_assoc,show 2*(4*q) = 8*q by omega,mul_comm]
    exact he
  have hL : 0 < L := Nat.div_pos (by omega) (by omega)
  have hLM : L ≤ M := by
    dsimp only [M]
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega)
  have hMP : 2*(M : ℝ) ≤ b.P := (by exact_mod_cast hM : 2*(M : ℝ) ≤ k).trans hkP
  have hMγ : 8*(M : ℝ) ≤ γ*(K i : ℝ) := by
    rw [← hP2]
    nlinarith only [hMP,mul_le_mul_of_nonneg_right hPu hP.le,hP.le]
  have hg' : γ*(K i : ℝ) ≤ b.g := (mul_le_mul_of_nonneg_right hγc hK₀.le).trans hg
  have hMK : 8*M ≤ K i := by
    exact_mod_cast hMγ.trans (mul_le_of_le_one_left hK₀.le hγ₁)
  have hMg : 8*M ≤ b.g := by exact_mod_cast hMγ.trans hg'
  have hI : a.r*K i ≤ b.m := by
    change a.r*K i ≤ a.t+a.r*K i
    omega
  have hα₀ : 0 ≤ b.α := by
    unfold Split.α Split.a
    rw [← mul_div_assoc, sub_nonneg]
    have hKₙ : 0 < K i := by exact_mod_cast hK₀
    have hr₀ : 0 < a.r := (by decide : 0 < 100).trans_le hpop.r_large
    have hm : 0 < b.m := (Nat.mul_pos hr₀ hKₙ).trans_le hI
    exact (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hI)
  have hN₀ : (0 : ℝ) < b.N := by
    have hg₀ : (0 : ℝ) < b.g := (mul_pos hγ hK₀).trans_le hg'
    have hgap := hpop.outside_gap
    exact hg₀.trans_le (by linarith only [hgap,mul_nonneg (show 0 ≤ min 1 c₁ by positivity) hK₀.le])
  have hβ' : b.β ≤ 1/4 := by linarith only [hβ,hα₀]
  have hO : 4*(a.r*b.g) ≤ 5*b.N := by
    unfold Split.β Split.e at hβ'
    rw [← mul_div_assoc] at hβ'
    have h := (div_le_iff₀ hN₀).mp (show (a.r : ℝ)*b.g/b.N ≤ 5/4 by linarith)
    exact_mod_cast (show (4 : ℝ)*((a.r : ℝ)*b.g) ≤ 5*(b.N : ℝ) by linarith only [h])
  have hκ' : (2 : ℝ)*k₀ ≤ γ*(K i : ℝ) := by
    simpa only [mul_comm (K i : ℝ) γ] using (div_le_iff₀ hγ).mp hKκ
  have hκK : 2*k₀ ≤ K i := by exact_mod_cast hκ'.trans (mul_le_of_le_one_left hK₀.le hγ₁)
  have hκg : k₀ ≤ b.g := by
    have hx : (k₀ : ℝ) ≤ 2*k₀ := by linarith only [show 0 ≤ (k₀ : ℝ) by positivity]
    exact_mod_cast hx.trans (hκ'.trans hg')
  have hKL' : k₀ ≤ K i-L := by omega
  have hRg : (2+(M : ℝ)+L)/(K i : ℝ) ≤ ε := by
    have h' : (L : ℝ) ≤ M := by exact_mod_cast hLM
    have h'' : 2 ≤ γ*(K i : ℝ)/2 := by
      have hm := mul_le_mul_of_nonneg_right hPu hP.le
      rw [mul_assoc,← pow_two,hP2] at hm
      have hP' : 8 ≤ b.P := hPu.trans (mul_le_of_le_one_left hP.le hγ₁)
      linarith only [hm,hP']
    apply (div_le_iff₀ hK₀).mpr
    nlinarith only [h',h'',hMγ,mul_le_mul_of_nonneg_right hγε hK₀.le]
  have hMP' : (M : ℝ) ≤ b.P := by linarith only [hMP,hP.le]
  have hM₂ : (M : ℝ)^2/(K i : ℝ) ≤ 1 := (div_le_one hK₀).mpr
    ((pow_le_pow_left₀ (by positivity) hMP' 2).trans_eq hP2)
  exact ⟨hr,hL,hMK,hMg,hO,by exact_mod_cast hKL,hKL',by change k₀ ≤ b.g+L; omega,hRg,hM₂⟩

end WindowTree
