module

public import FT.Base
public import FT.Family
public import FT.NumericDefs

@[expose] public section

/-! Consequences of rectangular disjointness for two slots. -/
open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)
local notation "Q" => qnum q

theorem cross_odds_bound (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hk : 0 < k) (hl : 0 < l) (hn : l+k ≤ n)
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val) :
    dens F * dens G ≤ odds K V l * odds K V k * ((1 - dens F) * (1 - dens G)) := by
  have := gr_nonempty (show k ≤ n by omega)
  exact Base.cross_odds F G hn hc (disjAvg_sq hn hl hk (Base.center_avg F))

private lemma excess_factor (F : Finset (Gr K V k)) (hk : 0 < k) (hkn : k < n)
    (hf : 1 < ratio F) : odds K V k * (1 - dens F) < dens F := by
  have hp := qnum_pos (field_gt_one K) (hk.trans hkn)
  have h := div_pos (qnum_pos (field_gt_one K) hk) hp
  rw [ratio, lt_div_iff₀ h, one_mul] at hf
  have ht : 0 < 1 - Q k / Q n :=
    sub_pos.mpr ((div_lt_one hp).mpr (qnum_strictMono (field_gt_one K) hkn))
  rw [Base.odds_eq hkn, div_mul_eq_mul_div, div_lt_iff₀ ht]
  linarith

theorem excess_pair (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hk : 0 < k) (hl : 0 < l) (hkn : k < n) (hln : l < n)
    (hf : 1 < ratio F) (hg : 1 < ratio G)
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val) : n < k+l := by
  have := gr_nonempty hkn.le
  have := gr_nonempty hln.le
  by_contra! hn
  have h1 := excess_factor F hk hkn hf
  have h2 := excess_factor G hl hln hg
  have h3 := cross_odds_bound F G hk hl (by omega) hc
  have h4 := mul_nonneg (Base.odds_nonneg hkn.le) (sub_nonneg.mpr (Base.dens_le F))
  have h5 := mul_nonneg (Base.odds_nonneg hln.le) (sub_nonneg.mpr (Base.dens_le G))
  linarith only [h3, mul_lt_mul_of_nonneg h1 h2 h4 h5]

theorem no_joins (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hk : 0 < k) (hl : 0 < l) (hkn : k < n) (hln : l < n)
    {h : ℕ} (hh : 1 ≤ h) (hd : k+l = n+h)
    (hc : ∀ A ∈ F, ∀ B ∈ G, A.val ⊔ B.val ≠ ⊤) :
    ratio F * ratio G * q^(2*h) ≤ 1 := by
  let X := F.map (annGr hkn.le).toEmbedding
  let Y := G.map (annGr hln.le).toEmbedding
  have hx : dens X = dens F := by
    simp only [X, dens, card_map, Fintype.card_congr (annGr hkn.le)]
  have hy : dens Y = dens G := by
    simp only [Y, dens, card_map, Fintype.card_congr (annGr hln.le)]
  have hxy : ∀ A ∈ X, ∀ B ∈ Y, ¬ Disjoint A.val B.val := by
    intro U hU W hW
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hU
    obtain ⟨B,hb,rfl⟩ := mem_map.mp hW
    change ¬ Disjoint A.val.dualAnnihilator B.val.dualAnnihilator
    rw [disjoint_iff, ← Submodule.dualAnnihilator_sup_eq, Submodule.dualAnnihilator_eq_bot_iff]
    exact hc A ha B hb
  have hcxy := cross_odds_bound X Y (by omega) (by omega) (by rw [Subspace.dual_finrank_eq]; omega) hxy
  rw [hx, hy, odds, odds, Subspace.dual_finrank_eq] at hcxy
  have hnum := Numeric.lambdaSq_bound («n» := n) (a := n-l) (b := n-k)
    (card_ge_two K) (by omega) (by omega) hh (by omega)
  rw [Nat.sub_sub_self hln.le, Nat.sub_sub_self hkn.le, mul_comm (Q l / Q n)] at hnum
  have := gr_nonempty hln.le
  have := gr_nonempty hkn.le
  have h0 : 0 ≤ dens F := by unfold dens; positivity
  have h1 : 0 ≤ dens G := by unfold dens; positivity
  have h2 := (mul_le_of_le_one_left (sub_nonneg.mpr (Base.dens_le G))
    (show 1 - dens F ≤ 1 by linarith)).trans (show 1 - dens G ≤ 1 by linarith)
  have hp := mul_nonneg (Base.odds_nonneg (Nat.sub_le n l)) (Base.odds_nonneg (Nat.sub_le n k))
  have hm := hcxy.trans (mul_le_of_le_one_right hp h2)
  have hq {j : ℕ} (hj : 0 < j) := qnum_pos (field_gt_one K) hj
  have hN := hq (hk.trans hkn)
  rw [ratio, ratio, div_mul_div_comm, div_mul_eq_mul_div, div_le_one
    (mul_pos (div_pos (hq hk) hN) (div_pos (hq hl) hN))]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans hnum

end FT
