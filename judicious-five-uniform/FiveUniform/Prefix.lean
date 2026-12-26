module

public import FiveUniform.Signs

@[expose] public section

section

noncomputable section

namespace RankFive

/-- Masses indexed by positive intersection sizes. -/
structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d

def Weights.load (w : Weights) (F P : ℝ) :=
  32 * (F*P^5 + w.a*P^4 + w.b*P^3 + w.c*P^2 + w.d*P)

def Weights.dot (w : Weights) (i j k l : ℝ) := i*w.a + j*w.b + k*w.c + l*w.d

def PrefixBounds {α : Type*} (R B : α → Weights) (w : Weights) (τ : ℝ) : Prop :=
  ((∀ i j k l : ℝ, ∃ x, (R x).dot i j k l + (B x).dot i j k l ≤
      w.dot i (j*7/15) (k/5) (l/13)) ∧
    (τ > 0 → 999/1000 * τ ≤ 14/100 ∧ 16*(999/1000)*τ ≤ w.dot 1 2 3 4)) ∨
  ((∀ i j k l : ℝ, ∃ x, (R x).dot i j k l + (B x).dot i j k l ≤
      w.dot i (j*12/25) (k*11/50) (l*11/115)) ∧
    (τ > 0 → 238/100 + 9*(999/1000)*τ ≤ w.dot 1 2 3 4))

end RankFive
end

end

section

/-! Squared chord comparisons for the prescribed load loss. -/

namespace RankFive.Prefix
noncomputable section
set_option maxHeartbeats 800000

def K : ℝ := 640/9*(999/1000)^2

def gap (m n t : ℝ) := K*t*(1-t)^2 - (m*(1-t)+n*t)^2

theorem interpolate {m n u v t : ℝ} (hu : u ≤ t) (hv : t ≤ v)
    (hv' : v ≤ 1/10) (h1 : 0 ≤ gap m n u) (h2 : 0 < gap m n v)
    (h3 : u = t → 0 < gap m n u) : 0 < gap m n t := by
  rcases eq_or_lt_of_le hu with he|he
  · exact he ▸ h3 he
  have h : 0 < v-u := by linarith
  have hp : 0 < K := by unfold K; norm_num
  have hh : 0 < K*(2-t-u-v) + (m-n)^2 :=
    add_pos_of_pos_of_nonneg (mul_pos hp (by linarith)) (sq_nonneg _)
  apply pos_of_mul_pos_right _ h.le
  calc
    0 < (v-t)*gap m n u + (t-u)*gap m n v +
        (t-u)*(v-t)*(v-u)*(K*(2-t-u-v)+(m-n)^2) := by
      have htt := sub_pos.mpr he
      have htv := sub_nonneg.mpr hv
      positivity
    _ = (v-u)*gap m n t := by unfold gap; ring

theorem between {m n u v t : ℝ} (hu : u ≤ t) (hv : t ≤ v)
    (hv' : v ≤ 1/10) (h1 : 0 < gap m n u) (h2 : 0 < gap m n v) :
    0 < gap m n t := interpolate hu hv hv' h1.le h2 (fun _ => h1)

theorem gapBound {m n L τ : ℝ} (h : 0 < gap m n L) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) : m*(1-L)+n*L < 16*(999/1000)*τ := by
  unfold gap K at h
  by_contra! hc
  have hh := pow_le_pow_left₀ (show 0 ≤ 16*(999/1000)*τ by positivity) hc 2
  linarith only [h,hh,heq]

theorem scalar26a {L τ : ℝ} (hL : 0 < L) (hL' : L ≤ 4/100) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) :
    L ≤ 22/1000 * (138/100 + 9*(999/1000)*τ) := by
  have h : 0 < gap 0 (16/9*(1000/22 - (138/100)/(4/100))) L :=
    interpolate hL.le hL' (by norm_num) (by norm_num [gap,K])
      (by norm_num [gap,K]) (fun he => False.elim (hL.ne he))
  linarith only [gapBound h ht heq,hL']

theorem scalar26b {L τ : ℝ} (hL : 4/100 ≤ L) (hL' : L ≤ 1/10) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) :
    L ≤ 147/1000 * (238/100 + 9*(999/1000)*τ) - 441/1000 := by
  have h : 0 < gap (16/9*(3 - 238/100)) (16/9*(1000/147 + 3 - 238/100)) L :=
    between hL hL' le_rfl (by norm_num [gap,K]) (by norm_num [gap,K])
  linarith only [gapBound h ht heq]

theorem cap16 {L τ : ℝ} (hL' : L ≤ 1/10) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) (hu : 999/1000*τ ≤ 14/100) : L ≤ 85/1000 := by
  by_contra! h
  have hg : 0 < gap (16*(14/100)) (16*(14/100)) L :=
    between h.le hL' le_rfl (by norm_num [gap,K]) (by norm_num [gap,K])
  linarith only [gapBound hg ht heq,hu]

theorem scalar16 {L τ F : ℝ} (hL : 5/100 ≤ L) (hL' : L ≤ 85/1000) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) (hf : (1-L)/32 ≤ F) :
    L ≤ 85/1000 * (16*(999/1000)*τ) - 104/1000*(1-F) := by
  have h : 0 < gap (104/85*(1-1/32)) (1000/85 + 104/85) L :=
    between hL hL' (by norm_num) (by norm_num [gap,K]) (by norm_num [gap,K])
  linarith only [gapBound h ht heq,hf]

theorem small16 {L τ : ℝ} (hL : 0 < L) (hL' : L ≤ 5/100) (ht : 0 ≤ τ)
    (heq : L*(1-L)^2 = 18/5*τ^2) : L < 4*(999/1000)*τ := by
  have h : 0 < gap 0 4 L := interpolate hL.le hL' (by norm_num) (by norm_num [gap,K])
      (by norm_num [gap,K]) (fun he => False.elim (hL.ne he))
  linarith only [gapBound h ht heq]

end
end RankFive.Prefix

end

section

/-!
For the final small-loss range, use the original loss L as coordinate
instead of Y = (1-L)/L. We scale D and the three C-values by d.
The squared margin is concave on this range.
-/

namespace RankFive.Prefix
noncomputable section
set_option maxHeartbeats 1200000

def b (x : ℝ) := 1 - 1/(1+x)^5

theorem basic {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < D x ∧ 0 < d x ∧ 0 ≤ b x ∧ d x < V2 x ∧ V2 x < V4s x ∧
    V3 x < V4s x ∧ V4s x ≤ V4 x := by
  have hp : 0 < 1-x := sub_pos.mpr hx'
  have hq : 0 < 1+x := by positivity
  have h1 := mul_pos (star2 x hx.le hx'.le) (mul_pos hp (pow_pos hq 4))
  have h2 := mul_pos (star3 x hx.le hx'.le) (mul_pos hp (pow_pos hq 4))
  refine ⟨?_, by unfold d; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 0 < 10 - 5*x^2 + x^4*(4-x^2) := by
      have ht : x^2 ≤ 1 := by nlinarith
      linarith only [ht, mul_nonneg (sq_nonneg (x^2)) (show 0 ≤ 4-x^2 by linarith),
        show x^4 = (x^2)^2 by ring]
    unfold D d
    linarith only [mul_pos (pow_pos hx 2) h3]
  · unfold b
    exact sub_nonneg.mpr (div_le_self zero_le_one
      (one_le_pow₀ (show 1 ≤ 1+x by linarith)))
  · norm_num [V2,V,U,d]
    linarith only [mul_pos (mul_pos (pow_pos hp 3) (pow_pos hq 4)) hq]
  · norm_num [V2,V4s,V,U]
    linarith only [h1]
  · norm_num [V3,V4s,V,U]
    linarith only [h2]
  · norm_num [V4s,V4,V,U]
    have hc := pow_le_pow_left₀ hp.le (show 1-x ≤ 2 by linarith) 3
    linarith only [mul_le_mul_of_nonneg_right hc (mul_pos hp (pow_pos hq 4)).le]

theorem lineSlope {x : ℝ} (hx : 1/25 ≤ x) (hx' : x < 1) :
    (1000/53-12)*(V3 x-V2 x) ≤ (1000/53-200/14)*(V4 x-V2 x) := by
  have hp : 0 < 1-x := sub_pos.mpr hx'
  have hq : 0 < 1+x := by linarith
  norm_num [V2,V3,V4,V,U]
  linarith only [mul_pos (lineSign x hx hx'.le) (mul_pos hp (pow_pos hq 4))]

theorem bmul (x g : ℝ) (i : ℕ) (hx : 0 < x) :
    (1+x) * b x * V x g i = ((1+x)^5-1)*U x g i := by
  unfold b V
  have h : 0 < 1+x := by positivity
  field_simp

def endpoint (x C : ℝ) := D x / (C + D x)

theorem signToGap {x B g : ℝ} {i : ℕ} (hx : 0 < x) (hD : 0 < D x)
    (hC : 0 < V x g i) (h : 0 < E x g i B) :
    0 < gap (b x) (1+B) (endpoint x (V x g i)) := by
  unfold E at h
  rw [← bmul x g i hx] at h
  have hq : 0 < (1+x)^2 := by positivity
  have hc : 0 < V x g i + D x := by positivity
  apply pos_of_mul_pos_right _ (mul_pos hq (pow_pos hc 3)).le
  convert h using 1
  unfold gap K endpoint
  field_simp
  ring

theorem topGap {m n : ℝ} (h₀ : 0 ≤ 19*m+n) (h : 19*m+n ≤ 357/10) :
    0 < gap m n (5/100) := by
  unfold gap K
  linarith only [pow_le_pow_left₀ h₀ h 2]

theorem flatTop {x : ℝ} (hx : 0 < x) (hx' : x ≤ 2/5) (hb : 0 ≤ b x) :
    0 < gap (b x) (1+1000/53) (5/100) := by
  apply topGap (by positivity)
  have hq : 0 < 1+x := by positivity
  have ht := pow_le_pow_left₀ hq.le (show 1+x ≤ 7/5 by linarith) 5
  have hh := one_div_le_one_div_of_le (pow_pos hq 5) ht
  unfold b
  linarith only [hh]

theorem slopedTop {x k : ℝ} (hx : 0 < x) (hx' : x ≤ 4/5)
    (hb : 0 ≤ b x) (hC : V2 x < V4 x) (h4 : 19*D x ≤ V4 x)
    (h2 : V2 x ≤ 19*D x) (hk : 0 ≤ k) (hk' : k*(V4 x-V2 x) = 1000/53-12) :
    0 < gap (b x-k*D x) (1+1000/53+k*V2 x) (5/100) := by
  apply topGap
  · linarith only [hb,hk',mul_le_mul_of_nonneg_left h4 hk]
  rcases le_total x (2/5) with hs|hs
  · have hq : 0 < 1+x := by positivity
    have ht := pow_le_pow_left₀ hq.le (show 1+x ≤ 7/5 by linarith) 5
    have hh := one_div_le_one_div_of_le (pow_pos hq 5) ht
    unfold b
    linarith only [hh,mul_le_mul_of_nonneg_left h2 hk]
  · have hq : 0 < 1+x := by positivity
    have h1 := middle x hs hx'
    have h3 : (1+x)*(1-b x)*(V4 x - V2 x) =
        U x (1/4) 4 - U x (53/1000) 2 := by
      unfold V4 V2 V b
      field_simp
      ring
    apply (mul_le_mul_iff_right₀ (mul_pos hq (sub_pos.mpr hC))).mp
    linarith only [h3,h1,congrArg (· * ((1+x)*(19*D x - V2 x))) hk']

theorem shiftGap {x C m n v : ℝ} (h : 0 < gap (b x) (1+v) (endpoint x C))
    (hc : 0 < C + D x) (he : m*C + n*D x = b x*C + (1+v)*D x) :
    0 < gap m n (endpoint x C) := by
  have hh : m*(1-endpoint x C)+n*endpoint x C =
      b x*(1-endpoint x C)+(1+v)*endpoint x C := by
    unfold endpoint
    field_simp
    linarith only [he]
  unfold gap at h ⊢
  rwa [hh]

theorem end_le {x C L : ℝ} (hc : 0 < C + D x) :
    endpoint x C ≤ L ↔ D x*(1-L) ≤ C*L := by
  unfold endpoint
  rw [div_le_iff₀ hc]
  constructor <;> intro h <;> linarith only [h]

theorem end_ge {x C L : ℝ} (hc : 0 < C + D x) :
    L ≤ endpoint x C ↔ C*L ≤ D x*(1-L) := by
  unfold endpoint
  rw [le_div_iff₀ hc]
  constructor <;> intro h <;> linarith only [h]

theorem geometry {x L τ W : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hL : 0 < L) (hL' : L ≤ 5/100) (ht : 0 ≤ τ) (heq : L*(1-L)^2 = 18/5*τ^2)
    (hW : W ≤ 1000/53*L)
    (hsmall : x ≤ 1/25 → D x*(1-L) ≤ V4s x*L)
    (hbig : 1/25 ≤ x → D x*(1-L) ≤ V4 x*L ∧
      ∀ k : ℝ, 0 ≤ k → k*(V4 x-V2 x) = 1000/53-12 →
        W ≤ 1000/53*L-k*(D x*(1-L)-V2 x*L)) :
    b x*(1-L)+L+W < 16*(999/1000)*τ := by
  obtain ⟨hD,hd,hb,hd2,h2s,_,hs4⟩ := basic hx hx'
  have hv2 := hd.trans hd2
  have hvs := hv2.trans h2s
  have hv4 := hvs.trans_le hs4
  have hv24 := h2s.trans_le hs4
  rcases le_total x (1/25) with hs|hs
  · have h₀ := (end_le (add_pos hvs hD)).mpr (hsmall hs)
    have h₁ : 0 < gap (b x) (1+1000/53) (endpoint x (V4s x)) :=
      signToGap hx hD hvs (by rw [show (28:ℝ)/100 = 7/25 by norm_num]; exact E42 x hx hs)
    have h₂ := flatTop hx (by linarith) hb
    have h₃ := between h₀ hL' (by norm_num) h₁ h₂
    linarith only [gapBound h₃ ht heq,hW]
  obtain ⟨h4,hw⟩ := hbig hs
  have h19 : 19*D x ≤ V4 x := by
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith only [h4,mul_le_mul_of_nonneg_left hL' hD.le]
  have h8 : x ≤ 4/5 := by
    by_contra! h
    linarith only [h19,high4 x h.le hx'.le]
  have hbreak : V2 x ≥ 19*D x → x ≤ 19/50 ∧
      0 < gap (b x) (1+1000/53) (endpoint x (V2 x)) := by
    intro h2
    have h38 : x ≤ 19/50 := by
      by_contra! h
      linarith only [h2,high2 x h.le hx'.le]
    exact ⟨h38,signToGap hx hD hv2 (E22 x hs h38)⟩
  rcases le_total (D x*(1-L)) (V2 x*L) with h2|h2
  · have h19' : 19*D x ≤ V2 x := by
      apply (mul_le_mul_iff_left₀ hL).mp
      linarith only [h2,mul_le_mul_of_nonneg_left hL' hD.le]
    obtain ⟨h38,h₁⟩ := hbreak h19'
    have h₀ := (end_le (add_pos hv2 hD)).mpr h2
    have h₂ := flatTop hx (by linarith) hb
    have h₃ := between h₀ hL' (by norm_num) h₁ h₂
    linarith only [gapBound h₃ ht heq,hW]
  let k := (1000/53-12)/(V4 x-V2 x)
  have hk : 0 ≤ k := div_nonneg (by norm_num) (sub_nonneg.mpr hv24.le)
  have hk' : k*(V4 x-V2 x) = 1000/53-12 := div_mul_cancel₀ _ (sub_pos.mpr hv24).ne'
  have h₀ := (end_le (add_pos hv4 hD)).mpr h4
  have h₁ : 0 < gap (b x-k*D x) (1+1000/53+k*V2 x) (endpoint x (V4 x)) := by
    have hg : 0 < gap (b x) (1+12) (endpoint x (V4 x)) :=
      signToGap hx hD hv4 (E44 x hs h8)
    apply shiftGap hg (add_pos hv4 hD)
    linarith only [congrArg (· * D x) hk']
  have h₃ : 0 < gap (b x-k*D x) (1+1000/53+k*V2 x) L := by
    rcases le_total (V2 x) (19*D x) with hc|hc
    · exact between h₀ hL' (by norm_num) h₁ (slopedTop hx h8 hb hv24 h19 hc hk hk')
    · have hj := (end_ge (add_pos hv2 hD)).mpr h2
      have hu : endpoint x (V2 x) ≤ 5/100 := by
        apply (end_le (add_pos hv2 hD)).mpr
        linarith only [hc]
      apply between h₀ hj (by linarith) h₁
      apply shiftGap (hbreak hc).2 (add_pos hv2 hD)
      ring
  linarith only [gapBound h₃ ht heq, hw k hk hk']

end
end RankFive.Prefix

end

section

/-! Compare the balanced saving with the all-red choice. -/

namespace RankFive.Prefix
noncomputable section
set_option maxHeartbeats 1800000

theorem convexCap {t C₂ C₃ C₄ C₀ u v w L : ℝ}
    (h : t ≤ C₀*L + (C₂-C₀)*u + (C₃-C₀)*v + (C₄-C₀)*w)
    (h₀ : C₀ ≤ C₄) (h₂ : C₂ ≤ C₄) (h₃ : C₃ ≤ C₄)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v+w ≤ L) : t ≤ C₄*L := by
  linarith only [h,mul_le_mul_of_nonneg_right h₂ hu,mul_le_mul_of_nonneg_right h₃ hv,
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h₀)]

theorem convexLine {t C₂ C₃ C₄ C₀ u v w L : ℝ}
    (h : t ≤ C₀*L + (C₂-C₀)*u + (C₃-C₀)*v + (C₄-C₀)*w)
    (h₀ : C₀ ≤ C₂) (h₂ : C₂ < C₄)
    (h₃ : (1000/53-12)*(C₃-C₂) ≤ (1000/53-200/14)*(C₄-C₂))
    (hv : 0 ≤ v) (hs : u+v+w ≤ L)
    (k : ℝ) (hk : 0 ≤ k) (hk' : k*(C₄-C₂) = 1000/53-12) :
    1000/53*u + 200/14*v + 12*w ≤ 1000/53*L-k*(t-C₂*L) := by
  have hc : k*(C₃-C₂) ≤ 1000/53-200/14 := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr h₂)).mp
    linarith only [h₃,congrArg (· * (C₃-C₂)) hk']
  linarith only [mul_le_mul_of_nonneg_left h hk, mul_le_mul_of_nonneg_right hc hv,
    congrArg (· * w) hk',mul_le_mul_of_nonneg_right hs (mul_nonneg hk (sub_nonneg.mpr h₀)), hs]

theorem redCost {w : Weights} {x F L : ℝ} (hx : 0 < x)
    (htot : F + w.a + w.b + w.c + w.d = 1) (he : F*(1+x)^5 = 1-L)
    (hr : 1-L ≤ w.load F ((1-x)/2)) :
    D x*(1-L) ≤ d x*L + (V2 x-d x)*(53/1000*w.b) +
      (V3 x-d x)*(14/100*w.c) + (V4 x-d x)*(1/4*w.d) := by
  unfold Weights.load at hr
  norm_num [D,d,V2,V3,V4,V,U]
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (1+x)^4 by positivity),
    congrArg (· * (1-x)^4) he, congrArg (· * ((1-x)^4 * (1+x)^4)) htot]

theorem smallRed {w : Weights} {x F L τ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hL : 0 < L) (hL' : L ≤ 5/100) (ht : 0 ≤ τ) (heq : L*(1-L)^2 = 18/5*τ^2)
    (htot : F + w.a + w.b + w.c + w.d = 1) (he : F*(1+x)^5 = 1-L)
    (hs : 16*(999/1000)*τ ≤ w.dot 1 2 3 4)
    (hsav : 53/1000*w.b + 14/100*w.c + 1/4*w.d ≤ L)
    (hstar : 7/9 ≤ F → 53/1000*w.b + 14/100*w.c + 28/100*w.d ≤ L) :
    w.load F ((1-x)/2) ≤ 1-L := by
  by_contra! hr
  have hcost := redCost hx htot he hr.le
  obtain ⟨_,_,_,h₀,h₂,h₃,h₄⟩ := basic hx hx'
  have hu := mul_nonneg (by norm_num : (0 : ℝ) ≤ 53/1000) w.hb
  have hv := mul_nonneg (by norm_num : (0 : ℝ) ≤ 14/100) w.hc
  have hsmall : x ≤ 1/25 → D x*(1-L) ≤ V4s x*L := by
    intro h
    have hf : 7/9 ≤ F := by
      have hp := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity) (show 1+x ≤ 26/25 by linarith) 5
      have hF : 0 ≤ F := nonneg_of_mul_nonneg_left (he.symm ▸ (by linarith : 0 ≤ 1-L))
        (show 0 < (1+x)^5 by positivity)
      linarith only [mul_le_mul_of_nonneg_left hp hF,he,hL']
    have hid : (V4 x-d x)*(1/4*w.d) = (V4s x-d x)*(28/100*w.d) := by
      norm_num [V4,V4s,V,U,d]
      ring
    rw [hid] at hcost
    exact convexCap hcost (h₀.trans h₂).le h₂.le h₃.le hu hv (hstar hf)
  have hW : w.b + 2*w.c + 3*w.d ≤ 1000/53*L := by linarith only [hsav,w.hc,w.hd]
  have hgeom := geometry hx hx' hL hL' ht heq hW hsmall (by
    intro h
    refine ⟨convexCap hcost ((h₀.trans h₂).le.trans h₄) (h₂.le.trans h₄)
      (h₃.le.trans h₄) hu hv hsav, ?_⟩
    intro k hk hk'
    linarith only [convexLine hcost h₀.le (h₂.trans_le h₄) (lineSlope h hx') hv hsav k hk hk'])
  have hb : b x*(1-L) = 1-L-F := by
    unfold b
    have hq : 0 < 1+x := by positivity
    field_simp
    linarith only [he]
  unfold Weights.dot at hs
  linarith only [hgeom,hb,hs,htot]

end
end RankFive.Prefix

end

section

/-! From a pointwise table of bounds to the estimate on the common
load. The parameter t is twice the mixing coefficient. -/

namespace RankFive.Prefix
noncomputable section
set_option maxHeartbeats 1000000

def free (x t : ℝ) := (t*(1-x)^5 + (2-t)*(x+1)^5)/2

def Row (i j k l z : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ t : ℝ,
    free x t ≤ 1 ∧
    t*(1-x)^4 ≤ i ∧ t*(1-x)^3 ≤ j ∧
    t*(1-x)^2 ≤ k ∧ t*(1-x) ≤ l + z*(1-free x t) ∧
    (2-t)*(x+1)^4 ≤ i ∧ (2-t)*(x+1)^3 ≤ j ∧
    (2-t)*(x+1)^2 ≤ k ∧ (2-t)*(x+1) ≤ l + z*(1-free x t)

theorem tableI (l z : ℝ) (h : (l = 39/32 ∧ z = 0) ∨ (l = 117/100 ∧ z = 7/16)) :
    Row 1 (2029/2000) (43/40) l z := by
  intro x hx hx'
  let t := 2 - 1/(x+1)^4
  have hq : 0 < x + 1 := by positivity
  have h4 : 0 < (x+1)^4 := by positivity
  have h1 : t*(1-x)^4 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ h4).mp
    dsimp [t]; field_simp
    linarith only [rowI1 x hx hx']
  have h2 : (2-t)*(x+1)^4 = 1 := by dsimp [t]; field_simp; ring
  have h0 : free x t ≤ 1 := by
    unfold free
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx'),
      congrArg (· * (x+1)) h2]
  have hm : 0 ≤ 2-t := by dsimp [t]; simp; positivity
  have hb (n : ℕ) (hn : n ≤ 4) : (2-t)*(x+1)^n ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1 ≤ x + 1 by linarith) hn) hm).trans h2.le
  refine ⟨t, h0, h1, ?_, ?_, ?_, h2.le, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ h4).mp
    dsimp [t]; field_simp
    linarith only [rowI2 x hx hx']
  · apply (mul_le_mul_iff_left₀ h4).mp
    dsimp [t]; field_simp
    linarith only [rowI3 x hx hx']
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [zero_mul, add_zero]
      apply (mul_le_mul_iff_left₀ h4).mp
      dsimp [t]; field_simp
      linarith only [rowI4 x hx hx']
    · apply (mul_le_mul_iff_left₀ h4).mp
      unfold free
      dsimp [t]; field_simp
      linarith only [rowIstar x hx hx']
  · linarith only [hb 3 (by decide)]
  · linarith only [hb 2 (by decide)]
  · have := hb 1 (by decide)
    rw [pow_one] at this
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith

def base (x : ℝ) := (x+1)^2/(1+x^2)

theorem baseEst {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    free x (base x) ≤ 1 ∧
    base x*(1-x)^4 ≤ 1 ∧ base x*(1-x)^3 ≤ 1 ∧
    base x*(1-x)^2 ≤ 1 ∧ base x*(1-x) ≤ 111/100 ∧
    (2-base x)*(x+1)^4 ≤ 647/500 ∧ (2-base x)*(x+1)^3 ≤ 11/10 ∧
    (2-base x)*(x+1)^2 ≤ 1 ∧ (2-base x)*(x+1) ≤ 111/100 := by
  have h : 0 < 1+x^2 := by positivity
  have hB : 2-base x = (1-x)^2/(1+x^2) := by unfold base; field_simp; ring
  have hp : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have ha : base x*(1-x)^2 ≤ 1 := by
    unfold base; field_simp
    linarith only [rowII3 x hx hx']
  have hd : base x*(1-x) ≤ 111/100 := by
    unfold base; field_simp
    linarith only [rowII4 x hx hx']
  have hbase : 0 ≤ base x := by unfold base; positivity
  have he := mul_le_mul_of_nonneg_right ha hp
  have hf := mul_le_mul_of_nonneg_right he hp
  refine ⟨?_, ?_, ?_, ha, hd, ?_, ?_, ?_, ?_⟩
  · unfold free
    rw [hB]
    unfold base
    field_simp
    linarith only [mul_nonneg (show 0 ≤ x^4 by positivity)
      (show 0 ≤ 5 - 3*x^2 by nlinarith)]
  · linarith only [hf, show (1-x)^2 ≤ 1 by nlinarith]
  · linarith only [he, hx]
  · rw [hB]; field_simp; linarith only [rowII1 x hx hx']
  · rw [hB]; field_simp; linarith only [rowII2 x hx hx']
  · rw [hB]; field_simp; linarith only [rowII3 x hx hx']
  · rw [hB]
    apply le_trans _ hd
    unfold base
    field_simp
    linarith only [mul_nonneg hp hx]

theorem tableII : Row (647/500) (11/10) 1 (111/100) 0 := by
  intro x hx hx'
  obtain ⟨h,a,b,c,d,e,f,g,j⟩ := baseEst hx hx'
  refine ⟨base x,h,?_,?_,c,?_,e,f,g,?_⟩ <;> linarith

theorem pairEst {a b P Q : ℝ} (hq : 0 < Q) (h : 0 ≤ a*Q + b*P - 2*P*Q) :
    (2 - b/Q)*P ≤ a := by
  field_simp
  linarith

theorem maxEst {u v P a : ℝ} (hp : 0 ≤ P) (h : u*P ≤ a) (g : v*P ≤ a) :
    max u v * P ≤ a := by
  rw [max_mul_of_nonneg _ _ hp]
  exact max_le h g

theorem blueEst {t Q b : ℝ} (hq : 0 < Q) (h : 2 - b/Q ≤ t) :
    (2-t)*Q ≤ b := by
  apply (le_div_iff₀ hq).mp
  linarith

theorem tableIII : Row (1019/1000) (1401/1400) (849/800) (2483/2000) 0 := by
  intro x hx hx'
  have hp : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hq : 0 < x+1 := by positivity
  obtain ⟨h,a,b,c,d,_,_,_,_⟩ := baseEst hx hx'
  let t := max (base x)
    (max (2 - (1019/1000)/(x+1)^4)
    (max (2 - (1401/1400)/(x+1)^3)
    (max (2 - (849/800)/(x+1)^2) (2 - (2483/2000)/(x+1)))))
  have ht : base x ≤ t := le_max_left _ _
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold free at h ⊢
    have hl := pow_le_pow_left₀ hp (show 1-x ≤ x+1 by linarith) 5
    linarith only [h,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl)]
  · unfold t
    refine maxEst (by positivity) ?_ ?_
    · linarith only [a]
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII11 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII12 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII13 x hx hx']
    apply pairEst (by positivity); linarith only [rowIII14 x hx hx']
  · unfold t
    refine maxEst (by positivity) ?_ ?_
    · linarith only [b]
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII21 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII22 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII23 x hx hx']
    apply pairEst (by positivity); linarith only [rowIII24 x hx hx']
  · unfold t
    refine maxEst (by positivity) ?_ ?_
    · linarith only [c]
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII31 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII32 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII33 x hx hx']
    apply pairEst (by positivity); linarith only [rowIII34 x hx hx']
  · simp only [zero_mul, add_zero]
    unfold t
    refine maxEst (by positivity) ?_ ?_
    · linarith only [d]
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII41 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII42 x hx hx']
    refine maxEst (by positivity) ?_ ?_
    · apply pairEst (by positivity); linarith only [rowIII43 x hx hx']
    apply pairEst (by positivity); linarith only [rowIII44 x hx hx']
  · apply blueEst (by positivity)
    unfold t
    simp only [le_max_iff, le_refl, true_or, or_true]
  · apply blueEst (by positivity)
    unfold t
    simp only [le_max_iff, le_refl, true_or, or_true]
  · apply blueEst (by positivity)
    unfold t
    simp only [le_max_iff, le_refl, true_or, or_true]
  · simp only [zero_mul, add_zero]
    apply blueEst (by positivity)
    unfold t
    simp only [le_max_iff, le_refl, or_true]

theorem weighted {i j k l z x F : ℝ} {r b : Weights}
    (hrow : Row i j k l z) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hf : 8*z*(r.d+b.d) ≤ F)
    (he : r.load F ((1-x)/2) = b.load F ((x+1)/2)) :
    r.load F ((1-x)/2) ≤ F + r.dot i (2*j) (4*k) (8*l) + b.dot i (2*j) (4*k) (8*l) := by
  obtain ⟨t,h,a,c,d,e,f,g,m,n⟩ := hrow x hx hx'
  have hh := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr h)
  unfold free at hh e n
  unfold Weights.load at he ⊢
  unfold Weights.dot
  linarith only [he,congrArg (· * t) he, hh,
    mul_le_mul_of_nonneg_right a r.ha, mul_le_mul_of_nonneg_right c r.hb,
    mul_le_mul_of_nonneg_right d r.hc, mul_le_mul_of_nonneg_right e r.hd,
    mul_le_mul_of_nonneg_right f b.ha, mul_le_mul_of_nonneg_right g b.hb,
    mul_le_mul_of_nonneg_right m b.hc, mul_le_mul_of_nonneg_right n b.hd]

theorem balanced {i j k l z F : ℝ} {r b : Weights}
    (hrow : Row i j k l z) (hF : 0 ≤ F) (hf : 8*z*(r.d+b.d) ≤ F) :
    ∃ P : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ r.load F P = b.load F (1-P) ∧
      r.load F P ≤ F + r.dot i (2*j) (4*k) (8*l) + b.dot i (2*j) (4*k) (8*l) := by
  let f := fun P : ℝ => r.load F P - b.load F (1-P)
  have hc : Continuous f := by unfold f Weights.load; fun_prop
  have h : 0 ∈ Set.Icc (f 0) (f 1) := by
    simp only [Set.mem_Icc, f, Weights.load]
    constructor <;> linarith [r.ha,r.hb,r.hc,r.hd,b.ha,b.hb,b.hc,b.hd]
  obtain ⟨P, ⟨hP,hP'⟩, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn h
  change r.load F P - b.load F (1-P) = 0 at he
  have he' := sub_eq_zero.mp he
  refine ⟨P,hP,hP',he',?_⟩
  rcases le_total P (1/2) with hp|hp
  · have h1 : (1 - (1-2*P))/2 = P := by ring
    have h2 : (1-2*P+1)/2 = 1-P := by ring
    have hw := weighted (x:=1-2*P) hrow (by linarith) (by linarith) hf
      (by rw [h1,h2]; exact he')
    rwa [h1] at hw
  · have h1 : (1 - (2*P-1))/2 = 1-P := by ring
    have h2 : (2*P-1+1)/2 = P := by ring
    rw [add_comm r.d] at hf
    have hw := weighted (x:=2*P-1) hrow (by linarith) (by linarith) hf
      (by rw [h1,h2]; exact he'.symm)
    rw [h1] at hw
    linarith only [hw,he']

end
end RankFive.Prefix

end

section

namespace RankFive
open Prefix

set_option maxHeartbeats 1200000 in

theorem prefixChoice {α : Type*} (R B : α → Weights) (w : Weights) (F τ L : ℝ)
    (hF : 0 ≤ F) (htot : F + w.a + w.b + w.c + w.d = 1)
    (ht : 0 ≤ τ) (_hL : 0 ≤ L) (hL' : L ≤ 1/10) (heq : L*(1-L)^2 = 18/5*τ^2)
    (hred : ∃ x, R x = w ∧ (B x).dot 1 1 1 1 = 0)
    (hd : ∀ x, (R x).d + (B x).d ≤ w.d)
    (havg : PrefixBounds R B w τ) :
    ∃ x P, 0 ≤ P ∧ P ≤ 1 ∧ (R x).load F P ≤ 1-L ∧ (B x).load F (1-P) ≤ 1-L := by
  by_contra hno
  have hbad {i j k l z : ℝ} (hrow : Row i j k l z) (hz : 0 ≤ z)
      (hf : 8*z*w.d ≤ F) (x : α) :
      1-L < F + (R x).dot i (2*j) (4*k) (8*l) + (B x).dot i (2*j) (4*k) (8*l) := by
    obtain ⟨p,hp,hp',he,hh⟩ := balanced (r:=R x) (b:=B x) hrow hF
      ((mul_le_mul_of_nonneg_left (hd x) (by positivity : 0 ≤ 8*z)).trans hf)
    by_contra! h
    exact hno ⟨x,p,hp,hp',hh.trans h,he.ge.trans (hh.trans h)⟩
  have hI := hbad (tableI (39/32) 0 (Or.inl ⟨rfl,rfl⟩)) le_rfl (by simpa using hF)
  have htpos (hl : 0 < L) : 0 < τ := by
    by_contra! hn
    have he : τ = 0 := le_antisymm hn ht
    have h1 : 0 < 1-L := by linarith
    rw [he] at heq
    linarith only [heq,mul_pos hl (pow_pos h1 2)]
  rcases havg with ⟨hav,hs⟩ | ⟨hav,hs⟩
  · obtain ⟨x,hx⟩ := hav 1 (2*(2029/2000)) (4*(43/40)) (8*(39/32))
    have hi := hI x
    unfold Weights.dot at hi hx
    have hsav : 53/1000*w.b + 14/100*w.c + 1/4*w.d < L := by
      linarith only [hi,hx,htot,w.hb,w.hc,w.hd]
    have hl : 0 < L := by linarith only [hsav,w.hb,w.hc,w.hd]
    obtain ⟨hc,hdeg⟩ := hs (htpos hl)
    obtain ⟨y,hy,hyb⟩ := hred
    have hblue (p : ℝ) : (B y).load F p = 32*F*p^5 := by
      unfold Weights.dot at hyb
      have ha := (B y).ha
      have hb := (B y).hb
      have hc' := (B y).hc
      have hd' := (B y).hd
      unfold Weights.load
      rw [show (B y).a = 0 by linarith,show (B y).b = 0 by linarith,
        show (B y).c = 0 by linarith,show (B y).d = 0 by linarith]
      ring
    have hf : (1-L)/32 < F := by
      by_contra! h
      refine hno ⟨y,0,le_rfl,zero_le_one,?_,?_⟩
      · simp [Weights.load]; linarith
      · rw [hblue]
        linarith
    rcases le_total (5/100) L with hbig|hsmall
    · obtain ⟨z,hz⟩ := hav (1019/1000) (2*(1401/1400)) (4*(849/800)) (8*(2483/2000))
      have hb := hbad tableIII le_rfl (by simpa using hF) z
      have hsc := scalar16 hbig (cap16 hL' ht heq hc) ht heq hf.le
      unfold Weights.dot at hz hb hdeg
      linarith only [hb,hz,hsc,hdeg,htot]
    have hstar : 7/9 ≤ F → 53/1000*w.b + 14/100*w.c + 28/100*w.d ≤ L := by
      intro h7
      obtain ⟨z,hz⟩ := hav 1 (2*(2029/2000)) (4*(43/40)) (8*(117/100))
      have hb := hbad (tableI (117/100) (7/16) (Or.inr ⟨rfl,rfl⟩)) (by norm_num)
        (by linarith only [htot,h7,w.ha,w.hb,w.hc]) z
      unfold Weights.dot at hb hz
      linarith only [hb,hz,htot,w.hb,w.hc,w.hd]
    have hlF : F < 1-L := by
      have hsc := small16 hl hsmall ht heq
      unfold Weights.dot at hdeg
      linarith only [hsc,hdeg,w.ha,w.hb,w.hc,htot]
    let f := fun v : ℝ => F*(1+v)^5
    have hcont : Continuous f := by unfold f; fun_prop
    have hleft : f 0 < 1-L := by simpa [f] using hlF
    have hright : 1-L < f 1 := by unfold f; linarith
    obtain ⟨v,⟨hv,hv'⟩,he⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show 1-L ∈ Set.Icc (f 0) (f 1) from ⟨hleft.le,hright.le⟩)
    have hv0 := hv.lt_of_ne (by intro h; rw [h] at hleft; exact hleft.ne he)
    have hv1 := hv'.lt_of_ne (by intro h; rw [h] at he; exact hright.ne' he)
    change F*(1+v)^5 = 1-L at he
    refine hno ⟨y,(1-v)/2,by linarith,by linarith,?_,?_⟩
    · rw [hy]
      exact smallRed hv0 hv1 hl hsmall ht heq htot he hdeg hsav.le hstar
    · rw [hblue]
      linarith only [he]
  · obtain ⟨x,hx⟩ := hav 1 (2*(2029/2000)) (4*(43/40)) (8*(39/32))
    have hi := hI x
    unfold Weights.dot at hi hx
    have hl : 0 < L := by linarith only [hi,hx,htot,w.hb,w.hc,w.hd]
    have hdeg := hs (htpos hl)
    unfold Weights.dot at hdeg
    rcases le_total L (4/100) with h|h
    · linarith only [hi,hx,htot,hdeg,hF,w.hb,w.hc,w.hd,scalar26a hl h ht heq]
    · obtain ⟨y,hy⟩ := hav (647/500) (2*(11/10)) (4*1) (8*(111/100))
      have hb := hbad tableII le_rfl (by simpa using hF) y
      unfold Weights.dot at hb hy
      linarith only [hb,hy,htot,hdeg,hF,w.hb,w.hc,w.hd,scalar26b h hL' ht heq]

end RankFive

end
