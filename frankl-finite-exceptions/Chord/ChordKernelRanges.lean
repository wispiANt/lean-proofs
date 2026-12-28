module

public import Chord.ChordRankGeometry

@[expose] public section

open Set

namespace Chord

theorem chordKernel_geometric_ranges {n k : ℕ} (hk₀ : 0 < k) (hk : k < n) {f p : ℝ}
    (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    let δ := x-((k : ℝ)+f)
    let h := (d : ℝ)⁻¹
    f*(1+h) > 2*x*h → c ∈ Icc (91/100 : ℝ) (11/10) →
    ((2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1) →
      2*v ≤ (d : ℝ) ∧ (1-f)*c*h ≤ (33/50)*x*h ∧ (1-f)*c*h ≤ 73/1000 := by
  intro d u v c x δ h hfmu hc hAlt
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hd' : 0 < h := inv_pos.mpr hd
  have he : x = u+f*c := by dsimp only [x,c]; ring
  have hev : v = u+c := by dsimp only [c]; ring
  have hxδ : x = (k : ℝ)+f+δ := by dsimp only [δ]; ring
  have hcx : u ≤ x := by rw [he]; exact le_add_of_nonneg_right (mul_nonneg hf.1.le (by linarith only [hc.1]))
  have hc₀ : 0 ≤ c := by linarith only [hc.1]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hf' : 0 ≤ 1-f := sub_nonneg.mpr hf.2.le
  have hβ : c < 1 → δ = 1 := fun hh => hAlt.elim (fun ha => (hh.not_ge ha.2.2).elim) id
  have hdimSmall : c < 1 → 2*((k : ℝ)+2) ≤ (d : ℝ) := by
    intro hsmall
    have hx' : x = k+f+1 := by rw [hxδ,hβ hsmall]
    have ht : f*((d : ℝ)-1) > 2*((k : ℝ)+1) := by
      have hh := (mul_lt_mul_of_pos_right hfmu hd)
      have hi : h*(d : ℝ) = 1 := inv_mul_cancel₀ hd.ne'
      rw [show f*(1+h)*(d : ℝ) = f*((d : ℝ)+1) by
        rw [mul_assoc,add_mul,one_mul,hi],mul_assoc _ h,hi,mul_one,hx'] at hh
      nlinarith only [hh]
    have hDnon : 0 ≤ (d : ℝ)-1 := by simp [d,Nat.cast_succ]
    have hgt : 2*((k : ℝ)+1) < (d : ℝ)-1 :=
      ht.trans_le (mul_le_of_le_one_left hDnon hf.2.le)
    have hn : 2*(k+1) < d-1 := by
      apply (Nat.cast_lt (α := ℝ)).mp
      rw [Nat.cast_sub (show 1 ≤ d by dsimp [d]; omega)]
      push_cast
      exact hgt
    exact_mod_cast (show 2*(k+2) ≤ d by omega)
  have hbase : 5/3 ≤ u := by
    by_cases hc₁ : 1 ≤ c
    · have hδ₀ : 2/3 < δ := hAlt.elim (fun hh => hh.1) (fun hh => hh ▸ (by norm_num))
      have hδ₁ : δ ≤ 1 := hAlt.elim (fun hh => hh.2.1) le_of_eq
      have hu := chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp hc₁ hδ₀ hδ₁
      linarith only [hu.1,hk₁]
    · have hc' := lt_of_not_ge hc₁
      have hu : (k : ℝ)+1 ≤ u := by
        rw [hβ hc'] at hxδ
        nlinarith only [hxδ,he,mul_nonneg hf.1.le (sub_nonneg.mpr hc'.le)]
      linarith only [hu,hk₁]
  have hvhalf : 2*v ≤ (d : ℝ) := by
    by_cases hc₁ : 1 ≤ c
    · have hδ₀ : 2/3 < δ := hAlt.elim (fun hh => hh.1) (fun hh => hh ▸ (by norm_num))
      have hδ₁ : δ ≤ 1 := hAlt.elim (fun hh => hh.2.1) le_of_eq
      obtain ⟨_,hu,hdim⟩ :=
        chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp hc₁ hδ₀ hδ₁
      have hdim' : 3*(k : ℝ)+4 ≤ (d : ℝ) := by exact_mod_cast hdim
      linarith only [hu,hdim',hev,hc.2,hk₁]
    · have hc' := lt_of_not_ge hc₁
      have hV : v ≤ (k : ℝ)+2 := by
        rw [hβ hc'] at hxδ
        nlinarith only [hxδ,he,hev,mul_nonneg hf' (sub_nonneg.mpr hc'.le)]
      linarith only [hV,hdimSmall hc']
  refine ⟨hvhalf,?_,?_⟩
  · have hC : c ≤ (33/50)*x := by linarith only [hbase,hcx,hc.2]
    have hC' : (1-f)*c ≤ c := mul_le_of_le_one_left hc₀ (by linarith only [hf.1])
    exact mul_le_mul_of_nonneg_right (hC'.trans hC) hd'.le
  · by_cases hc₁ : 1 ≤ c
    · have hx' : 5/3+f ≤ x := by
        rw [he]
        nlinarith only [hbase,mul_nonneg hf.1.le (sub_nonneg.mpr hc₁)]
      have hf'' : (10/3)*h < f*(1-h) := by
        have hh := mul_le_mul_of_nonneg_right hx' hd'.le
        nlinarith only [hfmu,hh]
      have hh : h < 1 := by
        by_contra! hh
        have ht := mul_nonpos_of_nonneg_of_nonpos hf.1.le (sub_nonpos.mpr hh)
        nlinarith only [hf'',ht,hd']
      have hfBound : (10/3)*h/(1-h) ≤ f := (div_le_iff₀ (sub_pos.mpr hh)).mpr hf''.le
      have hquad : (11/10)*(h-(10/3)*h^2/(1-h)) ≤ 73/1000 := by
        have hden := sub_pos.mpr hh
        have hnum : (11/10)*(h*(1-h)-(10/3)*h^2) ≤ (73/1000)*(1-h) := by
          nlinarith only [sq_nonneg (h-(3519/28600 : ℝ))]
        calc
          _ = ((11/10)*(h*(1-h)-(10/3)*h^2))/(1-h) := by field_simp [hden.ne']
          _ ≤ _ := (div_le_iff₀ hden).mpr hnum
      calc
        _ ≤ (11/10)*((1-f)*h) := by
          calc
            _ = c*((1-f)*h) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hc.2 (mul_nonneg hf' hd'.le)
        _ ≤ _ := by
          apply le_trans _ hquad
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hh' := mul_le_mul_of_nonneg_right hfBound hd'.le
          rw [div_mul_eq_mul_div,show (10/3 : ℝ)*h*h = (10/3)*h^2 by ring] at hh'
          nlinarith only [hh']
    · have hc' := lt_of_not_ge hc₁
      rw [hβ hc'] at hxδ
      have hfBound : 4*h ≤ f := by
        have hh : 2+f ≤ x := by linarith only [hk₁,hxδ]
        have ht := mul_le_mul_of_nonneg_right hh hd'.le
        nlinarith only [hfmu,ht,mul_nonneg hf.1.le hd'.le]
      have hh : (1-f)*h ≤ 1/16 := by
        nlinarith only [sq_nonneg (h-1/8),mul_le_mul_of_nonneg_right hfBound hd'.le]
      calc
        _ ≤ (1-f)*h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hf' hc'.le) hd'.le
        _ ≤ _ := hh.trans (by norm_num)

end Chord
