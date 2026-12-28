module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Tree.ClipScales
public import Joined.Tree.ClipTail

@[expose] public section

open Filter
open scoped Topology

namespace WindowTree

/-- An explicit slow even group count for the growing-width clip.
The three normalized errors have numerical negative exponents for
every moment order up to twelve. -/
theorem growing_clip_slow_scales (s H K C : ℝ) (hs : 1 ≤ s)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hwidth : 1/K ≤ C*H^2) :
    let B := 1+H*s^2
    let A := s/B
    let q : ℕ := 2*⌊A^(1/100 : ℝ)⌋₊
    let L := ⌈s*A^(1/50 : ℝ)⌉₊
    let M := 4*(q : ℝ)*L
    1 ≤ A →
      H*M ≤ 16*A^(-97/100 : ℝ) ∧
      M^3/K ≤ 4096*C*B*A^(-91/100 : ℝ) ∧
      ∀ j : ℕ, B*M^j ≤ s^(j+1)*16^j*A^(3*(j : ℝ)/100-1) := by
  intro B A q L M hA
  have hApos : 0 < A := by linarith
  let R := A^(1/50 : ℝ)
  let Q := A^(1/100 : ℝ)
  let U := A^(3/100 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hA (by norm_num)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hqr : (q : ℝ) ≤ 2*Q := by
    dsimp [q,Q]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hQ) (by norm_num)
  have hLR : s*R ≤ L := Nat.le_ceil _
  have hunit : (1 : ℝ) ≤ s*R := one_le_mul_of_one_le_of_one_le hs hR
  have hL : (L : ℝ) ≤ 2*s*R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ s*R by positivity)
    change (L : ℝ) < s*R+1 at h
    linarith only [h,hunit]
  have hclip : M ≤ 8*q*s*R := by
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ (q : ℝ) by positivity)]
  have hRU : Q*R = U := by
    dsimp [Q,R,U]
    rw [← Real.rpow_add hApos]
    norm_num
  have hqs : 8*(q : ℝ)*R ≤ 16*U := by
    have hh := mul_le_mul_of_nonneg_right hqr (show 0 ≤ R from hR.trans' zero_le_one)
    rw [mul_assoc, hRU] at hh
    linarith only [hh]
  obtain ⟨hM₁,hM₂⟩ := growingClip_scale s H K q R M C (by linarith) hH (by positivity)
    (by linarith) (by dsimp [M]; positivity) hC hclip hwidth
  have hHs : H*s ≤ 1/A := by
    rw [le_div_iff₀ hApos]
    change H*s*(s/B) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ (by dsimp [B]; positivity), one_mul]
    dsimp [B]
    nlinarith
  refine ⟨hM₁.trans ?_, hM₂.trans ?_, fun j => ?_⟩
  · calc
      8*(q : ℝ)*R/A ≤ 16*U/A := div_le_div_of_nonneg_right hqs hApos.le
      _ = _ := by
        rw [mul_div_assoc]
        dsimp [U]
        rw [← Real.rpow_sub_one hApos.ne']; congr 1; norm_num
  · have hpre : 512*C*(q : ℝ)^3*R^3 = C*(8*(q : ℝ)*R)^3 := by ring
    rw [hpre]
    have hq₃ := pow_le_pow_left₀ (show 0 ≤ 8*(q : ℝ)*R by positivity) hqs 3
    calc
      _ ≤ C*(16*U)^3*(1/A)*B := by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hq₃ hC) hHs (mul_nonneg hH (by linarith))
          (by positivity)
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        have hpow : U^3 = A^(9/100 : ℝ) := by
          dsimp [U]
          rw [← Real.rpow_mul_natCast hApos.le]
          congr 1
          norm_num
        rw [mul_pow, hpow]
        have h := Real.rpow_sub_one (x := A) (y := (9/100 : ℝ)) hApos.ne'
        rw [show (9/100-1 : ℝ) = -91/100 by norm_num] at h
        rw [h]
        ring
  · have hm := growingClip_tail_scale s H q R M j (by linarith) hH (by dsimp [M]; positivity) hclip
    refine hm.trans ?_
    calc
      _ ≤ s^(j+1)*(16*U)^j/A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hqs j) (by positivity)) hApos.le
      _ = _ := by
        rw [mul_pow,mul_assoc,mul_div_assoc,mul_div_assoc]
        dsimp [U]
        rw [← Real.rpow_mul_natCast hApos.le, ← Real.rpow_sub_one hApos.ne']
        congr 3
        ring

end WindowTree

namespace WindowTree

/-- The reciprocal of the effective growing width is exactly
1/s + Hs. Thus the clip's scale parameter diverges under the
growing-width assumptions of §26.2. -/
theorem growing_clip_effective_width (s H : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    (hHs : Tendsto (fun i => H i*s i) atTop (𝓝 0))
    (hH : ∀ᶠ i in atTop, 0 ≤ H i) :
    Tendsto (fun i => s i/(1+H i*(s i)^2)) atTop atTop := by
  let d i := (s i)⁻¹ + H i*s i
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, Function.comp_apply, add_zero] using (tendsto_inv_atTop_zero.comp hs).add hHs
  refine tendsto_atTop.mpr fun x => ?_
  let y := max 1 x
  have hy₁ : (1 : ℝ) ≤ y := le_max_left _ _
  have hy : 0 < y := by linarith
  have hsmall : ∀ᶠ i in atTop, d i < 1/y :=
    (tendsto_order.mp hd).2 _ (by positivity)
  filter_upwards [hH, tendsto_atTop.mp hs 1, hsmall] with i hHi hsi hdi
  have hs' : (0 : ℝ) < s i := by linarith
  let B := 1+H i*(s i)^2
  have hB : (0 : ℝ) < B := by dsimp [B]; positivity
  have he : d i = B/s i := by
    dsimp [d,B]
    field_simp
  rw [he] at hdi
  have hdy := (div_lt_div_iff₀ hs' hy).mp hdi
  exact (le_max_right (1 : ℝ) x).trans ((le_div_iff₀ hB).mpr (by linarith only [hdy]))

set_option maxHeartbeats 900000 in
/-- With the explicit even group count, the scale terms of §26.2
vanish. The tail-to-moment argument needs these for the powers j ≤ 11. -/
theorem growing_clip_scale_limits (s H K : ℕ → ℝ) (C : ℝ)
    (hs : Tendsto s atTop atTop)
    (hHs : Tendsto (fun i => H i*s i) atTop (𝓝 0))
    (hH : ∀ᶠ i in atTop, 0 ≤ H i) (hK : ∀ᶠ i in atTop, 0 < K i)
    (hC : 0 ≤ C) (hwidth : ∀ᶠ i in atTop, 1/K i ≤ C*(H i)^2) :
    let B := fun i => 1+H i*(s i)^2
    let A := fun i => s i/B i
    let q := fun i => 2*⌊(A i)^(1/100 : ℝ)⌋₊
    let L := fun i => ⌈s i*(A i)^(1/50 : ℝ)⌉₊
    let M := fun i => 4*(q i : ℝ)*L i
    Tendsto q atTop atTop ∧
      Tendsto (fun i => H i*M i) atTop (𝓝 0) ∧
      Tendsto (fun i => (M i)^3/K i/B i) atTop (𝓝 0) ∧
      ∀ j : ℕ, j ≤ 11 → Tendsto (fun i => B i*(M i)^j/(s i)^(j+1)) atTop (𝓝 0) := by
  intro B A q L M
  have hA : Tendsto A atTop atTop := growing_clip_effective_width s H hs hHs hH
  have hsp : ∀ᶠ i in atTop, 1 ≤ s i := tendsto_atTop.mp hs 1
  have hBp : ∀ᶠ i in atTop, 0 < B i := hH.mono fun i hi => by dsimp [B]; positivity
  have hsA : ∀ᶠ i in atTop, 1 ≤ A i := tendsto_atTop.mp hA 1
  have hbounds : ∀ᶠ i in atTop,
      H i*M i ≤ 16*(A i)^(-97/100 : ℝ) ∧
      (M i)^3/K i ≤ 4096*C*B i*(A i)^(-91/100 : ℝ) ∧
      ∀ j : ℕ, B i*(M i)^j ≤ (s i)^(j+1)*16^j*(A i)^(3*(j : ℝ)/100-1) := by
    filter_upwards [hsp,hH,hwidth,hsA] with i hsi hHi hwi hAi
    exact growing_clip_slow_scales (s i) (H i) (K i) C hsi hHi hC hwi hAi
  have hzero (t : ℝ) (ht : t < 0) : Tendsto (fun i => (A i)^t) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr ht)).comp hA
    exact h.congr (fun i => by simp)
  refine ⟨?_,?_,?_,?_⟩
  · have hf := (tendsto_nat_floor_atTop (α := ℝ)).comp ((tendsto_rpow_atTop
      (show (0 : ℝ) < 1/100 by norm_num)).comp hA)
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_atTop.mp hf n] with i hi
    change n ≤ 2*⌊(A i)^(1/100 : ℝ)⌋₊
    have hh : n ≤ ⌊(A i)^(1/100 : ℝ)⌋₊ := hi
    omega
  · refine squeeze_zero' (hH.mono (fun i hi => mul_nonneg hi (by dsimp [M]; positivity)))
      (hbounds.mono fun i hi => hi.1) ?_
    simpa only [mul_zero] using (hzero _ (by norm_num : (-97/100 : ℝ) < 0)).const_mul 16
  · refine squeeze_zero' (g := fun i => (4096*C)*(A i)^(-91/100 : ℝ)) ?_ ?_ ?_
    · filter_upwards [hBp,hK] with i hi hKi
      exact div_nonneg (div_nonneg (by dsimp [M]; positivity) hKi.le) hi.le
    · filter_upwards [hBp,hbounds] with i hi hb
      apply (div_le_iff₀ hi).mpr
      exact hb.2.1.trans_eq (by ring)
    · simpa only [mul_zero] using (hzero _ (by norm_num : (-91/100 : ℝ) < 0)).const_mul (4096*C)
  · intro j hj
    have hj' : (j : ℝ) ≤ 11 := by exact_mod_cast hj
    have ht : 3*(j : ℝ)/100-1 < 0 := by linarith
    refine squeeze_zero' (g := fun i => (16 : ℝ)^j*(A i)^(3*(j : ℝ)/100-1)) ?_ ?_ ?_
    · filter_upwards [hBp,hsp] with i hi hsi
      exact div_nonneg (mul_nonneg hi.le (by dsimp [M]; positivity)) (pow_nonneg (by linarith) _)
    · filter_upwards [hsp,hbounds] with i hsi hb
      apply (div_le_iff₀ (pow_pos (by linarith) _)).mpr
      exact (hb.2.2 j).trans_eq (by ring)
    · simpa only [mul_zero] using (hzero _ ht).const_mul ((16 : ℝ)^j)

end WindowTree

namespace WindowTree

set_option maxHeartbeats 900000 in
/-- The positive-tail and boundary-rejection conclusions in §26.2
once the stated rank-tail bounds are available at the chosen L. -/
theorem growing_clip_tail_limits (s B L U d : ℕ → ℝ) (C : ℝ) (p : ℕ)
    (hC : 0 ≤ C) (hp : 52 ≤ p)
    (hA : Tendsto (fun i => s i/B i) atTop atTop)
    (hdata : ∀ᶠ i in atTop, 0 < s i ∧ 0 < B i ∧ 0 ≤ U i ∧
      s i*(s i/B i)^(1/50 : ℝ) ≤ L i ∧
      U i ≤ C*s i*(s i/L i)^p ∧
      d i ≤ C*((s i/L i)^p+B i/L i)) :
    Tendsto (fun i => U i/B i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, L i*d i ≤ 2*C*B i := by
  have hp' : (52 : ℝ) ≤ p := by exact_mod_cast hp
  have hp'' : (51 : ℝ) ≤ ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 51 ≤ p-1 by omega)
  have hpNeg : 1-(p : ℝ)/50 < 0 := by linarith
  have hpNonpos : 1-((p-1 : ℕ) : ℝ)/50 ≤ 0 := by linarith
  have hBpos : ∀ᶠ i in atTop, 0 < B i := hdata.mono fun i hi => hi.2.1
  have hbound : ∀ᶠ i in atTop,
      U i ≤ C*B i*(s i/B i)^(1-(p : ℝ)/50) ∧
        L i*d i ≤ C*B i*(1+(s i/B i)^(1-((p-1 : ℕ) : ℝ)/50)) := by
    filter_upwards [hdata] with i ⟨hsi,hBi,_,hLi,hUi,hdi⟩
    exact growingClip_probability_scale (s i) (B i) (L i) C (U i) (d i) p hsi hBi hC
      (by omega) hLi hUi hdi
  constructor
  · refine squeeze_zero' (g := fun i => C*(s i/B i)^(1-(p : ℝ)/50)) (hdata.mono fun i hi => div_nonneg hi.2.2.1 hi.2.1.le) ?_ ?_
    · filter_upwards [hBpos,hbound] with i hi hb
      apply (div_le_iff₀ hi).mpr
      exact hb.1.trans_eq (by ring)
    · have hz := (tendsto_rpow_neg_atTop (neg_pos.mpr hpNeg)).comp hA
      have hz' : Tendsto (fun i => (s i/B i)^(1-(p : ℝ)/50)) atTop (𝓝 0) :=
        hz.congr (fun i => by simp)
      simpa only [mul_zero] using hz'.const_mul C
  · filter_upwards [hA.eventually_ge_atTop (1 : ℝ),hBpos,hbound] with i hAi hBi hb
    have hi := Real.rpow_le_rpow_of_exponent_le hAi hpNonpos
    rw [Real.rpow_zero] at hi
    exact hb.2.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hi)
      (mul_nonneg hC hBi.le)).trans_eq (by ring))

end WindowTree
