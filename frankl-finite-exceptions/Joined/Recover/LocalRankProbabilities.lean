module

public import Joined.Recover.BarrierRankTail
public import Joined.Recover.LocalCountSums
public import Joined.Recover.LocalWindowSetup
public import Joined.Recover.NearbyRankTail

@[expose] public section

open Finset Classical

namespace Window.Recover

theorem rank_density_mono {Ω : Type*} (S : Finset Ω) (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ S, P x → Q x) :
    density S P ≤ density S Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩)

theorem rank_density_nonneg {Ω : Type*} (S : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    0 ≤ density S P := by unfold density; positivity

theorem rank_density_le_one {Ω : Type*} (S : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    density S P ≤ 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [density]
  · unfold density
    rw [div_le_one (by exact_mod_cast card_pos.mpr hn)]
    exact_mod_cast card_filter_le _ _

theorem rank_local_size_bounds {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hJ : b.K ≤ a.d) (k : ℕ) (hk : k ≤ a.d)
    (hR : (b.rank ((k : ℤ)-b.K)).Nonempty) :
    k ≤ b.m ∧ a.d-k ≤ b.N := by
  have ⟨_,hk',_,hL⟩ := rank_bounds hm hJ hR
  have hg : b.g = a.d-b.K := rfl
  omega

set_option maxHeartbeats 900000 in
/-- Express the short-prefix tail in rescaled rank units. -/
theorem nearby_rank_rescaled (a : Parameters) (J k Y : ℕ) (B : ℝ)
    (hr : 0 < a.r) (hv : 0 < a.ϑ) (hB : 1 ≤ B)
    (hSetup : LocalRankSetup a J Y)
    (hY : (a.r : ℝ)*(B/a.ϑ^2) ≤ Y) (hY' : (Y : ℝ) ≤ 2*B*a.r/a.ϑ^2)
    (hk : k ≤ a.d) (hkJ : J ≤ k) (hk2 : k ≤ 2*J)
    (hR : ((Split.pure a J).rank ((k : ℤ)-J)).Nonempty) :
    let z := (k : ℝ)-J
    density ((Split.pure a J).rank ((k : ℤ)-J)) (nearbyClass a B J) ≤
      4*Real.exp (-((1/3456 : ℝ)*min z (z^2*a.ϑ^2/B))) := by
  classical
  dsimp only
  let b := Split.pure a J
  let z := (k : ℝ)-J
  let v := a.ϑ
  let r : ℝ := a.r
  have hrp : 0 < r := by dsimp [r]; exact_mod_cast hr
  have hBp : 0 < B := by linarith
  have hYp : (0 : ℝ) < Y := lt_of_lt_of_le (by positivity : 0 < r*(B/v^2)) hY
  have hz : 0 ≤ z := by dsimp [z]; exact sub_nonneg.mpr (by exact_mod_cast hkJ)
  have ⟨hk₀,hl₀⟩ := rank_local_size_bounds b hSetup.cut_lt.le hSetup.inside_le k hk hR
  have ⟨hk₁,hl₁⟩ := hSetup.rates k (a.d-k) (by omega) hk2
  have h := nearby_rank_tail a J k (a.d-k) Y B hr hSetup.cut_pos hSetup.cut_lt hSetup.inside_le
    hk₀ hl₀ (by omega) hk₁ hl₁ hY hSetup.short_inside hSetup.short_outside
    ((by positivity : 0 ≤ 3*a.ϑ/4).trans hSetup.α_lower)
    ((by positivity : 0 ≤ 3*a.ϑ/4).trans hSetup.β_lower) hkJ
  change density (b.rank ((k : ℤ)-J)) _ ≤ 4*Real.exp (-(z/432)*min 1 (z*r/(4*Y))) at h
  change density (b.rank ((k : ℤ)-J)) _ ≤ 4*Real.exp (-((1/3456 : ℝ)*min z (z^2*v^2/B)))
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hrel : z*v^2/(8*B) ≤ z*r/(4*Y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := (le_div_iff₀ (sq_pos_of_pos hv)).mp hY'
    have hh' := mul_le_mul_of_nonneg_right hh hz
    change z*v^2*(4*(Y : ℝ)) ≤ z*r*(8*B)
    nlinarith only [hh']
  have hmin : (1/8 : ℝ)*min 1 (z*v^2/B) ≤ min 1 (z*r/(4*Y)) := by
    rw [mul_min_of_nonneg (1 : ℝ) (z*v^2/B) (by norm_num : (0 : ℝ) ≤ 1/8)]
    apply min_le_min (by norm_num)
    exact (by ring : (1/8 : ℝ)*(z*v^2/B)=z*v^2/(8*B)) ▸ hrel
  have hh := mul_le_mul_of_nonneg_left hmin (show 0 ≤ z/432 by positivity)
  have he : (z/432)*((1/8 : ℝ)*min 1 (z*v^2/B)) = (1/3456 : ℝ)*min z (z^2*v^2/B) := by
    rw [show (z/432)*((1/8 : ℝ)*min 1 (z*v^2/B)) =
        (1/3456 : ℝ)*(z*min 1 (z*v^2/B)) by ring,
      mul_min_of_nonneg (1 : ℝ) (z*v^2/B) hz, mul_one]
    rw [show z*(z*v^2/B)=z^2*v^2/B by ring]
  rw [he] at hh
  linarith only [hh]

end Window.Recover
