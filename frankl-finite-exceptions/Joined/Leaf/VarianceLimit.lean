module

public import Joined.Leaf.Facts
public import Joined.Leaf.Statements
public import Joined.Mean.Variance

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

theorem variance_step {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    VarianceStep s K p := by
  intro β H₁ C hβ hβ' _ hC δ _ _ Q hQ _ η hη
  obtain ⟨C₁,hC₁,hroom⟩ := design_room h
  obtain ⟨R,hR,hgr⟩ := group_bounds C β hC hβ hβ'
  have hc₀ : 0 < 20*R*C₁ := by positivity
  set ε := min 1 (η^2/(20*R*C₁)) with hε
  have hε₀ : 0 < ε := lt_min one_pos (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : 20*R*C₁*ε ≤ η^2 := by
    have := min_le_right 1 (η^2/(20*R*C₁))
    rw [← hε,le_div_iff₀ hc₀] at this
    linarith
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  obtain ⟨_,-,hF⟩ := long_facts h
  obtain ⟨C₃,-,hsc⟩ := h.2.2.2.2.2.2.1.1
  filter_upwards [hroom Q (by omega) 1 one_pos,sizes_eventually h,
    long_scale_le h.2.2.2.2.2.2.1 ε hε₀,hPT.eventually_ge_atTop (2*R*C₁),hsc,hF 1 one_pos]
    with i hroom hz hSP hP hsc hF b X hX D hD hs t ht
  obtain ⟨ρ,-,hr,hL,⟨i₁,i₂,i₃⟩,⟨o₁,o₂,o₃⟩,⟨ρ₀,ρ₁⟩,hh,hsl,hen,hfree,hB⟩ := hroom
  have hS := hz.scale
  have hPS := hz.scale_le
  have hB₁ : (p i).budget b ≤ (p i).scale := hz.budget_le
  have hP₀ : 0 < b.P := by linarith
  have hrep := hD.repeats_card
  have hhol := hD.holes_card
  obtain ⟨f₁,f₂⟩ := free_cards hD
  have hA : (D.A.card:ℝ) ≤ (s.params i).t := by exact_mod_cast (by omega : D.A.card ≤ (s.params i).t)
  have hsl' : (D.slots:ℝ) ≤ (((s.params i).r*b.g:ℕ):ℝ)-b.N := by
    rw [le_sub_iff_add_le]; exact_mod_cast (by omega : D.slots+b.N ≤ (s.params i).r*b.g)
  obtain ⟨-,-,hm,hm',hG⟩ := hgr D X (p i).coeff (p i).scale ρ (by omega) i₁ o₁ i₃ o₃ ρ₀ hS ρ₁
    (by linarith) (by linarith) hD.holes_sub hD.repeats_sub hD.inside hD.outside hX.bound
    hX.inside hX.outside hX.energy
  set U := R*(1+ρ*(p i).scale^2) with hU
  have hUB : U ≤ 2*R*C₁*(p i).budget b := by
    have : 1+ρ*(p i).scale^2 ≤ 2*C₁*(p i).budget b := by
      have := one_le_mul_of_one_le_of_one_le hC₁ hB
      linarith
    calc _ ≤ R*(2*C₁*(p i).budget b) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have hUK : U ≤ b.K := by
    rw [← hz.P_sq,sq]
    exact hUB.trans (mul_le_mul hP (hB₁.trans hPS) (by linarith) hP₀.le)
  have hUg : U ≤ 3*b.g := by
    have : (b.K:ℝ)/3 ≤ b.g := hF.g_ge
    linarith
  have hr₀ : (0:ℝ) < (s.params i).r := by exact_mod_cast (by omega : 0 < (s.params i).r)
  have hs₂ : ∑ x, (p i).coeff x^2 = (s.params i).r*(p i).scale^2 := by
    have := hsc.2.2.2.2.2.2.2
    rw [this]; field_simp
  have hbase : (baseVariance b (p i):ℝ) = fullVariance (s.params i) (p i).scale b.P := by
    rw [hz.base,fullVariance,hz.P_sq]
  have h₁ : (s.params i).r*b.K ≤ 2*D.Aᶜ.card := by
    have : (s.params i).r*b.K+(s.params i).t = b.m := hfree
    omega
  have h₂ : (s.params i).r*b.g ≤ 2*(univ.map D.label)ᶜ.card := by
    have h₃ : (0:ℝ) ≤ (s.params i).r*b.g := by positivity
    have h₄ := mul_le_mul_of_nonneg_right ρ₁ h₃
    have h₅ : (((s.params i).r*b.g:ℕ):ℝ) = b.N+D.slots+rootOffset Q (s.params i).r := by
      exact_mod_cast hrep.symm
    have h₆ : 36*(D.slots+rootOffset Q (s.params i).r) ≤ (s.params i).r*b.g := by
      have : (36*((D.slots:ℝ)+rootOffset Q (s.params i).r)) ≤ (s.params i).r*b.g := by
        push_cast at h₅ hsl
        linarith
      exact_mod_cast this
    omega
  have hmean := variance_mean D X (p i).coeff (p i).scale b.P U (by omega) hP₀ hX.inside hX.outside
    hs₂ hG h₁ h₂ hUK hUg t.σ t.τ ht.map_σ ht.map_τ
  set v₀ := fullVariance (s.params i) (p i).scale b.P with hv₀
  have hv₁ : v₀ ≤ (p i).scale^2/b.P^2 := by
    rw [hv₀,fullVariance]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) ?_) (sq_nonneg _)
    linarith [show 0 ≤ 1/((s.params i).r:ℝ) by positivity]
  have hpoint (x : D.Outcome) : ((t.variance x:ℝ)-baseVariance b (p i))^2 ≤
      (p i).scale^2/b.P^2*(v₀-(t.variance x:ℝ)) := by
    have a₁ : (t.variance x:ℝ) ≤ v₀ := variance_le D X (p i).coeff (p i).scale b.P (by omega) hP₀
      hX.inside hX.outside hs₂ x _ _ (ht.map_σ _) (ht.map_τ _)
    have a₂ : (0:ℝ) ≤ t.variance x := (t.variance x).2
    rw [hbase]
    calc _ = (v₀-(t.variance x:ℝ))*(v₀-(t.variance x:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc _ ≤ ∑ x, D.mass x*((p i).scale^2/b.P^2*(v₀-(t.variance x:ℝ))) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hm' x)
    _ = (p i).scale^2/b.P^2*∑ x, D.mass x*(v₀-(t.variance x:ℝ)) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ (p i).scale^2/b.P^2*(10*U/b.P^2) := mul_le_mul_of_nonneg_left hmean (by positivity)
    _ ≤ _ := by
      have hS₀ : 0 < (p i).scale := by linarith
      have e₁ : ((p i).scale/b.P)^4 ≤ ε := by
        have a₁ : (p i).scale/b.P ≤ ε := (div_le_iff₀ hP₀).mpr hSP.2
        calc _ ≤ ε^4 := pow_le_pow_left₀ (by positivity) a₁ 4
          _ ≤ ε := pow_le_of_le_one hε₀.le hε₁ (by norm_num)
      have hB₀ : 0 < (p i).budget b := by linarith
      rw [div_pow,le_div_iff₀ (by positivity)]
      calc _ = ((p i).scale/b.P)^4*(10*U) := by field_simp
        _ ≤ ε*(10*(2*R*C₁*(p i).budget b)) := by gcongr
        _ = 20*R*C₁*ε*(p i).budget b := by ring
        _ ≤ η^2*(p i).budget b := mul_le_mul_of_nonneg_right hε₂ hB₀.le
        _ ≤ η^2*((p i).budget b*(p i).budget b) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB₀.le hB) (by positivity)
        _ = _ := by ring

end WindowMean
