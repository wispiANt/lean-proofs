module

public import Joined.Recover.ExtraRankTotal
public import Joined.Recover.PositiveSelectedRanks
public import Joined.Recover.TiltSelectionCount
public import Joined.Recover.TiltSelectionMoment

@[expose] public section

open Finset Classical

namespace Window.Recover

private theorem exp_lower_tail {Ω : Type*} (S : Finset Ω) (Y : Ω → ℝ)
    {z t : ℝ} (hz : 0 ≤ z) :
    density S (fun X => Y X ≤ t) ≤
      Real.exp (z*t)*expectation S (fun X => Real.exp (-z*Y X)) := by
  classical
  unfold density expectation
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (((S.filter (fun X => Y X ≤ t)).card : ℝ)) =
      ∑ X ∈ S, if Y X ≤ t then (1 : ℝ) else 0 by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]]
  apply sum_le_sum
  intro X _
  split_ifs with h
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have hh := mul_le_mul_of_nonneg_left h hz
    linarith only [hh]
  · positivity

set_option maxHeartbeats 2100000 in
/-- The final positive-rank count, with the two Markov bounds derived
from the quadratic exponential moment of the median noise. -/
theorem tilt_selection_extra {a : Parameters} {D : Family a.n} {J Y : ℕ} {H s ε η : ℝ}
    (ha : a.Valid) (hr : 0 < a.r) (hv : 0 < a.ϑ) (hW : 0 < a.W)
    (hs : 0 ≤ s) (hH : 0 ≤ H) (hε : 0 < ε)
    (hM : (a.r : ℝ)*a.W/2 ≤ width a J)
    (hN : (a.r : ℝ)*a.W/2 ≤ (a.n-width a J : ℕ))
    (hSetup : LocalRankSetup a J Y) (hSlice : D ⊆ slice a.n a.d)
    (sel : TiltSelection a D J H s ε η)
    (hRates : let b := Split.pure a J; 0 ≤ b.α ∧ b.α ≤ 1 ∧ 0 ≤ b.β ∧ b.β ≤ 1)
    {B δ Λ q : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (hΛv : Λ*a.ϑ ≤ 1) (hv₁₆ : 16*a.ϑ ≤ 1) (hεB : 6*ε ≤ B)
    (hq : a.ϑ^2*sel.volume/(a.r : ℝ) ≤ q) (hq' : 512*q ≤ 1) :
    let e := (80*H*s/ε)/(a.ϑ^2*a.W)
    ((sel.family \ block a J).card : ℝ) ≤ pureAtom a J/a.ϑ*
      (Real.exp (3*B)*(3*ε+δ+B*Real.exp (2*Λ^2*q-Λ*δ))+
        Real.exp (1-5*B)+s*e*Real.exp (3*s)) := by
  classical
  dsimp only
  let b := Split.pure a J
  let v := a.ϑ
  have hv0 : v ≠ 0 := hv.ne'
  let L := centeredRankSlope b
  let V := ((slice a.n a.d).card : ℝ)
  let E := (80*H*s/ε)/(v^2*a.W)
  let p := Real.exp (2*Λ^2*q-Λ*δ)
  let R := sel.family \ block a J
  let I := (range (a.d-J+1)).filter (fun j : ℕ => 0<j ∧ v*j ≤ s)
  let f (j : ℕ) := b.W (j : ℤ)*density (b.rank (j : ℤ)) (· ∈ R)
  let φ := sel.leftWeight
  let ψ := sel.rightWeight
  let c := ((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ)
  have hVp : 0 < V := by
    have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans ha.2.2
    unfold V
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hd
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hP : 0 ≤ p := (Real.exp_pos _).le
  have hL : 0 < L := hv.trans_le hSetup.slope_lower
  have hAtom : b.W 0=pureAtom a J/V := by
    unfold Split.W V
    rw [pure_rank_count a hSetup.inside_le hSetup.cut_lt.le]
  have hW₀ := rankW_nonneg b 0
  have hN₀ : 0 < b.N := Nat.sub_pos_of_lt hSetup.cut_lt
  have hMoment (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
      expectation (b.rank 0) (fun X => Real.exp (-z*sel.noise X)) ≤
        Real.exp (2*z^2*sel.volume/(a.r : ℝ)) :=
    rank_tilt_quadratic b hSetup.cut_lt.le hSetup.cut_pos hN₀ hSetup.inside_le
      hSetup.inside_lt.le hSetup.outside_lt.le hr hRates.1 hRates.2.1 hRates.2.2.1
      hRates.2.2.2 φ ψ (fun i => ⟨(sel.leftBounds i).1, (sel.leftBounds i).2.trans (by norm_num)⟩) sel.rightBounds
      hz hz' sel.noise (sel.splitNoise _)
  have hNear₀ :
      density (b.rank 0) (fun X => sel.noise X ≤ -δ/v) ≤ p := by
    have h := exp_lower_tail (b.rank 0) sel.noise (z := Λ*v) (t := -δ/v)
      (show 0 ≤ Λ*v by positivity)
    have hh := hMoment (Λ*v) (by positivity) hΛv
    have he : Λ*v*(-δ/v)=-(Λ*δ) := by field_simp [hv0] <;> ring
    have hQ : 2*(Λ*v)^2*sel.volume/(a.r : ℝ) ≤ 2*Λ^2*q := by
      have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*Λ^2 by positivity)
      nlinarith only [hh,show 2*Λ^2*(v^2*sel.volume/(a.r : ℝ)) =
        2*(Λ*v)^2*sel.volume/(a.r : ℝ) by ring]
    refine h.trans ((mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.mpr hQ))
      (Real.exp_pos _).le).trans_eq ?_)
    rw [he,← Real.exp_add]
    unfold p
    congr 1
    ring
  have hFar₀ (j : ℕ) (hj : B < v*j) :
      density (b.rank 0) (fun X => sel.noise X ≤ 3*ε/v-j) ≤ Real.exp (1-8*v*j) := by
    have h := exp_lower_tail (b.rank 0) sel.noise (z := 16*v) (t := 3*ε/v-j)
      (show 0 ≤ 16*v by positivity)
    have hh := hMoment (16*v) (by positivity) hv₁₆
    have hQ : 2*(16*v)^2*sel.volume/(a.r : ℝ) ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 512)
      exact (show 2*(16*v)^2*sel.volume/(a.r : ℝ) = 512*(v^2*sel.volume/(a.r : ℝ)) by ring) ▸
        (hh.trans hq')
    refine h.trans ((mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.mpr hQ))
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : (16*v)*(3*ε/v-(j : ℝ)) = 48*ε-16*v*j := by field_simp [hv0] <;> ring
    rw [he]
    nlinarith only [hεB,hj]
  have hJ (j : ℕ) (hj : j ∈ I) : 0<j ∧ v*j ≤ s := (mem_filter.mp hj).2
  have hWj (j : ℕ) : b.W (j : ℤ) ≤ b.W 0*Real.exp (3*v*j) := by
    have he := rank_exponential_envelope b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
      hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt (j : ℤ)
    refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hW₀)
    push_cast
    exact mul_le_mul_of_nonneg_right hSetup.slope_upper (Nat.cast_nonneg _)
  have hBase (j : ℕ) (_ : j ∈ I) : f j ≤ b.W 0*Real.exp (3*v*j) := by
    unfold f
    exact ((mul_le_mul_of_nonneg_left (rank_density_le_one _ _) (rankW_nonneg b _)).trans_eq
      (mul_one _)).trans (hWj j)
  have hTransfer (j : ℕ) (hj : j ∈ I) :
      density (b.rank (j : ℤ)) (· ∈ R) ≤
        density (b.rank 0) (fun X => sel.noise X ≤ 3*ε/v-j)+E := by
    by_cases he : (b.rank (j : ℤ)).Nonempty
    · let k := J+j
      let l := a.d-k
      let t := 2*ε/v-(j : ℝ)
      have hej : (k : ℤ)-J=j := by dsimp [k]; omega
      have hk : k ≤ a.d := by
        have hh := mem_range.mp (mem_filter.mp hj).1
        change j < a.d-J+1 at hh
        have hJD := hSetup.inside_le
        dsimp [k]
        omega
      have hkl : k+l=a.d := Nat.add_sub_of_le hk
      have hK : (b.rank ((k : ℤ)-b.K)).Nonempty := by change (b.rank ((k : ℤ)-J)).Nonempty; rwa [hej]
      have ⟨hkm,hln⟩ := rank_local_size_bounds b hSetup.cut_lt.le hSetup.inside_le k hk hK
      have hCmp := rank_ramp_comparison b hSetup.cut_lt.le k l hkl hSetup.inside_le hkm
        hSetup.inside_lt.le hln hSetup.outside_lt.le φ ψ (fun x => (sel.leftBounds x).1)
        (fun x => (sel.rightBounds x).1) sel.noise c (sel.splitNoise _) t
        (show 0 < ε/v by positivity)
      have hMono : density (b.rank (j : ℤ)) (· ∈ R) ≤ density (b.rank (j : ℤ)) (fun X => sel.noise X ≤ t) := by
        apply rank_density_mono
        intro X hX hx
        have h := sel.scoreUpper X (sdiff_subset hx)
        have hRank : centeredAtWidth a X (width a J)=j := by
          rw [pure_centered_rank a J hr X]
          exact_mod_cast (show (((prefixCount (width a J) X : ℕ) : ℤ)-J)=(j : ℤ) from (mem_filter.mp hX).2)
        rw [hRank] at h
        dsimp [t]
        linarith only [h]
      have hError := rank_transfer_error_bound sel hr hv hW hε hM hN
      change (∑ x, φ x)/(b.m : ℝ)+(∑ x, ψ x)/(b.N : ℝ) ≤ 80*H/(v^2*a.W) at hError
      have hAbs : |(k : ℝ)-b.K| ≤ s/v := by
        change |((J+j : ℕ) : ℝ)- (J : ℝ)| ≤ s/v
        push_cast
        rw [show (J : ℝ)+j-J=j by ring,abs_of_nonneg (Nat.cast_nonneg _)]
        exact (le_div_iff₀ hv).mpr (by simpa only [mul_comm] using (hJ j hj).2)
      have hE' : |(k : ℝ)-(b.K : ℝ)| *(1/(ε/v))*((∑ x, φ x)/b.m+(∑ x, ψ x)/b.N) ≤ E := by
        have hR₀ : 0 ≤ (∑ x, φ x)/(b.m : ℝ)+(∑ x, ψ x)/(b.N : ℝ) := by
          exact add_nonneg
            (div_nonneg (sum_nonneg fun x _ => (sel.leftBounds x).1) (Nat.cast_nonneg _))
            (div_nonneg (sum_nonneg fun x _ => (sel.rightBounds x).1) (Nat.cast_nonneg _))
        have hh := mul_le_mul (mul_le_mul_of_nonneg_right hAbs (by positivity : 0 ≤ 1/(ε/v)))
          hError hR₀ (by positivity)
        refine hh.trans_eq ?_
        unfold E
        field_simp [hv0,hε.ne',hW.ne'] <;> ring
      have heq : t+ε/v=3*ε/v-(j : ℝ) := by dsimp [t]; ring
      have hej' : (k : ℤ)-b.K=j := hej
      rw [hej',heq] at hCmp
      exact hMono.trans (hCmp.trans (add_le_add_right hE' _))
    · have he' := not_nonempty_iff_eq_empty.mp he
      rw [he']
      simpa [density] using add_nonneg (rank_density_nonneg (b.rank 0) _) hE
  have hNear (j : ℕ) (hj : j ∈ I) (hjD : 3*ε+δ < v*j) (_ : v*j ≤ B) :
      f j ≤ b.W 0*Real.exp (3*v*j)*(p+E) := by
    have he : 3*ε/v-(j : ℝ) ≤ -δ/v := by
      apply le_of_mul_le_mul_right _ hv
      calc
        (3*ε/v-(j : ℝ))*v = 3*ε-v*j := by field_simp [hv0] <;> ring
        _ ≤ -δ := by linarith only [hjD]
        _ = (-δ/v)*v := by field_simp [hv0]
    have hh := rank_density_mono (b.rank 0) (fun X => sel.noise X ≤ 3*ε/v-j)
      (fun X => sel.noise X ≤ -δ/v) (fun _ _ hx => hx.trans he)
    have hc := (hTransfer j hj).trans (add_le_add_left (hh.trans hNear₀) E)
    exact mul_le_mul (hWj j) hc (rank_density_nonneg _ _) (by positivity)
  have hFar (j : ℕ) (hj : j ∈ I) (hjD : B < v*j) :
      f j ≤ b.W 0*Real.exp (3*v*j)*(Real.exp (1-8*v*j)+E) := by
    have hc := (hTransfer j hj).trans (add_le_add_left (hFar₀ j hjD) E)
    exact mul_le_mul (hWj j) hc (rank_density_nonneg _ _) (by positivity)
  have hSum := extra_rank_total I f hv (show 5*v ≤ 1 by linarith only [hv₁₆])
    hB hs (show 0 ≤ 3*ε+δ by positivity) hW₀ hP hE hJ hBase hNear hFar
  have h := selected_extra_rank_sum hSetup.inside_le hr hv hSlice sel
  change (R.card : ℝ)/V = ∑ j ∈ I, f j at h
  have h' := (div_le_iff₀ hVp).mp (h.trans_le hSum)
  rw [hAtom] at h'
  let Q := Real.exp (3*B)*(3*ε+δ+B*p)+Real.exp (1-5*B)+s*E*Real.exp (3*s)
  change (R.card : ℝ) ≤ ((pureAtom a J/V)/v)*Q*V at h'
  change (R.card : ℝ) ≤ pureAtom a J/v*Q
  exact h'.trans_eq (by field_simp [hVp.ne'] <;> ring)

end Window.Recover
