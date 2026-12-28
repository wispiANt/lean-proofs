module

public import Joined.NodePriceFraction

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_drift (m N K g b r L R : ℕ) (W W₂ P U : ℝ) (hr : 8 ≤ r) (hb : 1 ≤ b)
    (hK : 0 < K) (hg : 0 < g) (hl : L ≤ K) (hl' : L ≤ g) (hm : r*K ≤ 2*m) (hn : r*g ≤ 2*N)
    (hw : |(m:ℝ)-r*K| ≤ r*W) (hv : |(N:ℝ)-r*g| ≤ r*W₂)
    (hu : 0 ≤ U) (hW : 0 ≤ W) (hb' : b ≤ R)
    (hi : 4*R*(W+L)*U ≤ P*K) (ho : 4*R*(W₂+L)*U ≤ P*g)
    (i : ℤ) (hi' : i ∈ Ioc (-(L:ℤ)) L) :
    let k := ((K:ℤ)+i).toNat
    let l := ((g:ℤ)-i).toNat
    |((b*l-l:ℕ):ℝ)/(N-(l:ℝ))-((b*k-k:ℕ):ℝ)/(m-(k:ℝ))| * U ≤ P := by
  intro k l
  rw [mem_Ioc] at hi'
  have hk' : |(k:ℝ)-K| ≤ L := by
    have h : |(k:ℤ)-K| ≤ L := by rw [abs_le];unfold k;omega
    exact_mod_cast h
  have hl'' : |(l:ℝ)-g| ≤ L := by
    have h : |(l:ℤ)-g| ≤ L := by rw [abs_le];unfold l;omega
    exact_mod_cast h
  have h₁ := node_price_fraction m k K b r L W hr hb hK hl hm hw hk'
  have h₂ := node_price_fraction N l g b r L W₂ hr hb hg hl' hn hv hl''
  apply le_trans (mul_le_mul_of_nonneg_right ((abs_sub_le _ (((b:ℝ)-1)/(r-1)) _).trans
    (add_le_add h₂ ((abs_sub_comm _ _).le.trans h₁))) hu)
  have h₃ : 4*b*(W+L)*U ≤ 4*R*(W+L)*U := by gcongr
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  have hW₂ : 0 ≤ W₂ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hv) (by positivity)
  have h₃' : 4*b*(W₂+L)*U ≤ 4*R*(W₂+L)*U := by gcongr
  have h₄ : 2*b*(W₂+L)*U/g ≤ P/2 := by rw [div_le_iff₀ (by positivity)];linarith
  have h₅ : 2*b*(W+L)*U/K ≤ P/2 := by rw [div_le_iff₀ (by positivity)];linarith
  linarith

end Window.Pairs
