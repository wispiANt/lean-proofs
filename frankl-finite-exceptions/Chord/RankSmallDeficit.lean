module

import all Mathlib.Basic.Real.Basic
public import Chord.RankAdjacent
public import Chord.TiltStarHalf
public import Chord.FiniteQuota

@[expose] public section

open Filter Set
open scoped Topology

namespace Chord

private theorem binCDF_rank_two_thirds {d : ℕ} {k : ℕ} (hk : k < d) :
    binCDF d k (((k : ℝ)+2/3)/d) ≤ binCDF d 0 ((2/3 : ℝ)/d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let n := k+1
    let m := d-n
    have hnd : n+m = d := Nat.add_sub_of_le hk.le
    have hm : 0 < m := Nat.sub_pos_of_lt hk
    have h := binCDF_adjacent_rank_gt (n := n) (m := m) (by dsimp [n]; omega) hm
      (q := (1/3 : ℝ)) (by norm_num) le_rfl (Or.inr rfl)
    rw [hnd, show n-1 = k by simp [n]] at h
    have hl : (n : ℝ)-1/3 = (k : ℝ)+2/3 := by push_cast [n]; ring
    have hr : (k : ℝ)+2/3+1 = ((k+1 : ℕ) : ℝ)+2/3 := by push_cast; ring
    rw [hl,hr] at h
    exact h.le.trans (ih (by omega))

private theorem binCDF_rank_two_thirds_strict {d k : ℕ} (hk₀ : 0 < k) (hk : k < d) :
    binCDF d k (((k : ℝ)+2/3)/d) < binCDF d 0 ((2/3 : ℝ)/d) := by
  let m := d-k
  have hm : 0 < m := Nat.sub_pos_of_lt hk
  have hd : k+m = d := Nat.add_sub_of_le hk.le
  have h := binCDF_adjacent_rank_gt hk₀ hm (q := (1/3 : ℝ)) (by norm_num) le_rfl (Or.inr rfl)
  have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by rw [Nat.cast_sub hk₀]; simp
  rw [hd, show (k : ℝ)-1/3+1 = (k : ℝ)+2/3 by ring,
    show (k : ℝ)-1/3 = ((k-1 : ℕ) : ℝ)+2/3 by rw [hcast]; ring] at h
  exact h.trans_le (binCDF_rank_two_thirds (by omega))

private theorem binCDF_last {n : ℕ} (p : ℝ) : binCDF (n+1) n p = 1-p^(n+1) := by
  have h := add_pow p (1-p) (n+1)
  rw [show p+(1-p) = 1 by ring, one_pow, Finset.sum_range_succ] at h
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at h
  unfold binCDF
  rw [eq_sub_iff_add_eq]
  calc
    _ = (∑ i ∈ Finset.range (n+1), p^i*(1-p)^(n+1-i)*((n+1).choose i : ℝ)) + p^(n+1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := h.symm

private theorem rank_deriv_advantage {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 2/3) :
    let d := n+1
    let a := t/(d : ℝ)
    let b := ((k : ℝ)+t)/(d : ℝ)
    let A := binCDF d 0 a
    let B := binCDF d k b
    A ≤ B → binomialSlope n k b*(1-a) < B := by
  intro d a b A B hAB
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have ha₀ : 0 < a := div_pos ht₀ hd
  have hab : a < b := (div_lt_div_iff_of_pos_right hd).mpr (by exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hk₀))
  have hks : (k : ℝ)+2*t < (d : ℝ) := by
    have h : k+2 ≤ d := by dsimp [d]; omega
    have h' : (k : ℝ)+2 ≤ (d : ℝ) := by exact_mod_cast h
    linarith only [h',ht₁]
  have hb₁ : b < 1 := (div_lt_one hd).mpr (by linarith only [hks,ht₀])
  have h₁ : (((k : ℝ)+t)/(d : ℝ))+(t/(d : ℝ)) < 1 := by
    rw [← add_div]
    exact (div_lt_one hd).mpr (by linarith only [hks])
  have hbs : a+b < 1 := by simpa [a,b,add_comm] using h₁
  have hvar : a*(1-a) < b*(1-b) := by nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbs)]
  have hv : 0 < a*(1-a) := mul_pos ha₀ (sub_pos.mpr (hab.trans hb₁))
  have hzₐ : (d : ℝ)*a-0 = t := by dsimp only [a]; rw [mul_div_cancel₀ _ hd.ne',sub_zero]
  have hzᵦ : (d : ℝ)*b-k = t := by dsimp only [b]; rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel_left]
  have hJ := halfJ_strict_mono_variance (d := d) (Nat.ne_of_gt (Nat.cast_pos.mp hd))
    ha₀.le hab.le (show t ≤ 1 by linarith only [ht₁]) hv hvar
    (by push_cast; nlinarith [mul_nonneg hd.le ha₀.le])
    (by push_cast; nlinarith [mul_nonneg hd.le (ha₀.trans hab).le])
  have hJa := (binCDF_eq_halfJ (n := n) (Nat.zero_le n) ha₀ (hab.trans hb₁)).2
  have hJb := (binCDF_eq_halfJ hk.le (ha₀.trans hab) hb₁).2
  change (1-A)/binomialSlope n 0 a = (d : ℝ)*halfJ d a ((d : ℝ)*a-0) _ at hJa
  change (1-B)/binomialSlope n k b = (d : ℝ)*halfJ d b ((d : ℝ)*b-k) _ at hJb
  rw [hzₐ] at hJa
  rw [hzᵦ] at hJb
  have hL : 0 < binomialSlope n k b := by
    unfold binomialSlope
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk.le)) (pow_pos (ha₀.trans hab) _))
      (pow_pos (sub_pos.mpr hb₁) _)
  have hA : A = (1-a)^(n+1) := by simp [A, d, binCDF]
  have hLa : binomialSlope n 0 a = (1-a)^n := by simp [binomialSlope]
  have ha₁ := hab.trans hb₁
  have hq : 0 < 1-a := sub_pos.mpr ha₁
  have hAp : 0 < A := hA.symm ▸ pow_pos hq _
  have hAnon : 0 ≤ 1-A := by
    rw [hA]
    exact sub_nonneg.mpr (pow_le_one₀ hq.le (sub_le_self _ ha₀.le))
  have hleft : (1-A)/binomialSlope n 0 a < (1-B)/binomialSlope n k b := by
    have h := (mul_lt_mul_iff_of_pos_left hd).mpr hJ
    rwa [← hJa, ← hJb] at h
  by_contra! hcontra
  have hAl : A ≤ binomialSlope n k b*(1-a) := hAB.trans hcontra
  have hInv : 1/binomialSlope n k b ≤ (1-a)/A := by
    apply (div_le_div_iff₀ hL hAp).mpr
    simpa only [one_mul, mul_one, mul_comm] using hAl
  apply hleft.not_ge
  calc
    (1-B)/binomialSlope n k b ≤ (1-A)/binomialSlope n k b :=
      div_le_div_of_nonneg_right (sub_le_sub_left hAB 1) hL.le
    _ ≤ (1-A)*((1-a)/A) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv hAnon
    _ = (1-A)/binomialSlope n 0 a := by
      rw [hLa,hA,pow_succ]
      field_simp [hq.ne']

theorem binCDF_rank_small_deficit {n k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 2/3) :
    binCDF (n+1) k (((k : ℝ)+t)/(n+1 : ℕ)) < binCDF (n+1) 0 (t/(n+1 : ℕ)) := by
  let d := n+1
  let a (s : ℝ) := s/(d : ℝ)
  let b (s : ℝ) := ((k : ℝ)+s)/(d : ℝ)
  let A (s : ℝ) := binCDF d 0 (a s)
  let B (s : ℝ) := binCDF d k (b s)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hA (s : ℝ) : A s = (1-a s)^d := by simp [A,binCDF]
  have ha (s : ℝ) (hs : s ∈ Icc t (2/3 : ℝ)) : a s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (ht₀.trans_le hs.1) hd,(div_lt_one hd).mpr (by
      have hd₁ : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (by dsimp [d]; omega)
      linarith only [hs.2,hd₁])⟩
  change B t < A t
  by_cases hk' : k = n
  · have hd₂ : 2 ≤ d := by dsimp [d]; omega
    have hc₀ : 0 < (1-t)/(d : ℝ) := div_pos (by linarith only [ht₁]) hd
    have hc₁ : (1-t)/(d : ℝ) ≤ 1 := (div_le_one hd).mpr (by
      have hd₁ : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (by dsimp [d]; omega)
      linarith only [ht₀,hd₁])
    have hp := strict_bernoulli_sub hd₂ (ha t ⟨le_rfl,ht₁⟩).1 (ha t ⟨le_rfl,ht₁⟩).2.le
    have hq := strict_bernoulli_sub hd₂ hc₀ hc₁
    have hb : b t = 1-(1-t)/(d : ℝ) := by
      dsimp only [b, d]
      push_cast [hk']
      field_simp
      ring
    rw [mul_div_cancel₀ _ hd.ne',← hb] at hq
    rw [show (d : ℝ)*a t = t from mul_div_cancel₀ _ hd.ne',← hA] at hp
    have hB : B t = 1-b t^d := by dsimp only [B,d]; rw [hk',binCDF_last]
    linarith only [hp,hq,hB]
  have hAp (s : ℝ) (hs : s ∈ Icc t (2/3 : ℝ)) : 0 < A s := by
    rw [hA]
    exact pow_pos (sub_pos.mpr (ha s hs).2) _
  let R (s : ℝ) := B s/A s
  have hcont : ContinuousOn R (Icc t (2/3 : ℝ)) := by
    have hcA : Continuous A := by unfold A a binCDF; fun_prop
    have hcB : Continuous B := by unfold B b binCDF; fun_prop
    exact hcB.continuousOn.div hcA.continuousOn (fun s hs => (hAp s hs).ne')
  have hI : (Icc t (2/3 : ℝ)).Nonempty := ⟨t,le_rfl,ht₁⟩
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn hI hcont
  by_contra! hex
  have hRt : 1 ≤ R t := (le_div_iff₀ (hAp t ⟨le_rfl,ht₁⟩)).mpr (by simpa using hex)
  have hRs := hRt.trans (hmax (show t ∈ Icc t (2/3 : ℝ) from ⟨le_rfl,ht₁⟩))
  have hdom : A s ≤ B s := by
    simpa only [one_mul] using (le_div_iff₀ (hAp s hs)).mp hRs
  have hs' : s < 2/3 := by
    apply hs.2.lt_of_ne
    intro he
    have h := binCDF_rank_two_thirds_strict hk₀ (show k < d by dsimp [d]; omega)
    rw [he] at hdom
    exact h.not_ge hdom
  have hcomp := rank_deriv_advantage hk₀ (lt_of_le_of_ne hk hk') (ht₀.trans_le hs.1) hs.2 hdom
  let L₀ := binomialSlope n 0 (a s)
  let L₁ := binomialSlope n k (b s)
  have hD (j : ℕ) (hj : j ≤ n) (u : ℝ) :
      HasDerivAt (fun r : ℝ => binCDF d j ((u+r)/(d : ℝ)))
        (-binomialSlope n j ((u+s)/(d : ℝ))) s := by
    have h := (binCDF_hasDerivAt hj ((u+s)/(d : ℝ))).comp s
      (((hasDerivAt_id s).const_add u).div_const (d : ℝ))
    change HasDerivAt (fun r : ℝ => binCDF d j ((u+r)/(d : ℝ)))
      (-(d : ℝ)*binomialSlope n j ((u+s)/(d : ℝ))*(1/(d : ℝ))) s at h
    have he : -(d : ℝ)*binomialSlope n j ((u+s)/(d : ℝ))*(1/(d : ℝ)) =
        -binomialSlope n j ((u+s)/(d : ℝ)) := by field_simp [hd.ne']
    rwa [he] at h
  have hDA : HasDerivAt A (-L₀) s := by simpa only [A,a,L₀,zero_add] using hD 0 (Nat.zero_le n) 0
  have hDB : HasDerivAt B (-L₁) s := hD k hk k
  have hDR := hDB.div hDA (hAp s hs).ne'
  have hLa : L₀ = (1-a s)^n := by simp [L₀,binomialSlope]
  have hp : 0 < L₀ := by rw [hLa]; exact pow_pos (sub_pos.mpr (ha s hs).2) _
  have hAa : A s = L₀*(1-a s) := by rw [hA,hLa]; exact pow_succ _ _
  have hDRp : 0 < ((-L₁)*A s-B s*(-L₀))/(A s)^2 := by
    apply div_pos _ (pow_pos (hAp s hs) _)
    have h' := mul_lt_mul_of_pos_right hcomp hp
    change L₁*(1-a s)*L₀ < B s*L₀ at h'
    rw [hAa]
    linarith only [h']
  have htrend := hDR.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
  have htrend' := htrend.eventually (Ioi_mem_nhds hDRp)
  have hevent : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s (2/3 : ℝ) := Ioo_mem_nhdsGT hs'
  obtain ⟨r,hr,hder⟩ := (hevent.and htrend').exists
  have hdiff : 0 < (R r-R s)/(r-s) := by simpa only [slope_def_field, R, Pi.div_apply] using hder
  have hInc := (div_pos_iff.mp hdiff).resolve_right (by
    intro hneg
    exact (sub_pos.mpr hr.1).not_gt hneg.2)
  exact (sub_pos.mp hInc.1).not_ge (hmax ⟨hs.1.trans hr.1.le,hr.2.le⟩)

end Chord
