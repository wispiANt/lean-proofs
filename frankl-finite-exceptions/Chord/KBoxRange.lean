module

public import Chord.KBoxTable
public import Chord.KBoxC0
public import Chord.KBoxC1
public import Chord.KBoxC2
public import Chord.KBoxC3
public import Chord.KBoxC4
public import Chord.KBoxC5
public import Chord.KBoxC6
public import Chord.KBoxC7
public import Chord.KBoxC8
public import Chord.KBoxC9
public import Chord.KBoxC10
public import Chord.KBoxSmallSound
public import Chord.KBoxTail
public import Chord.ChordFiniteKernelRanges

@[expose] public section

/-! Both curvature expressions are nonnegative for every a > 0. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- a·N₀ (2e^{-a}+mY) ≤ Y²: the quotient ratio/Y increases -/
theorem slope_nonneg {a m : ℝ} (ha : 0 < a) (hm : m ∈ Icc (0 : ℝ) (1/2)) :
    0 ≤ 2*((1/2-excess a (m*a))/a)-m*ratio a (m*a) := by
  let f (t : ℝ) := Real.exp (m*t)*Y t
  let T (t : ℝ) := 2*Real.exp (-t)+m*Y t
  let H (t : ℝ) := Real.exp (m*t)*(Y t)^2/T t-∫ x in (0 : ℝ)..t, f x
  have hT {t : ℝ} (ht : 0 ≤ t) : 0 < T t := by
    have : 0 ≤ Y t := by unfold Y; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
    have := mul_nonneg hm.1 this; have := Real.exp_pos (-t); unfold T; linarith
  have hf : Continuous f := by unfold f Y; fun_prop
  have dY (t : ℝ) : HasDerivAt Y (Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp.const_sub 1
    rw [show Real.exp (-t) = -(Real.exp (-t)*-1) by ring]; exact h
  have dE (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp
    rw [show -Real.exp (-t) = Real.exp (-t)*-1 by ring]; exact h
  have dH {t : ℝ} (ht : 0 ≤ t) : HasDerivAt H (Real.exp (m*t)*((Y t)^2*(2-m)*Real.exp (-t))/(T t)^2) t := by
    have h₁ : HasDerivAt (fun t => Real.exp (m*t)) (Real.exp (m*t)*m) t := by
      simpa using ((hasDerivAt_id t).const_mul m).exp
    have h₂ := ((h₁.mul ((dY t).fun_pow 2)).div (((dE t).const_mul 2).add ((dY t).const_mul m)) (hT ht).ne').sub
      (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
    convert h₂ using 1
    have hn := (hT ht).ne'
    have e : f t = Real.exp (m*t)*Y t := rfl
    rw [e]
    simp only [Pi.mul_apply,Pi.add_apply]
    change _ = _/(T t)^2-_
    rw [eq_sub_iff_add_eq,div_add' _ _ _ (pow_ne_zero 2 hn)]
    congr 1
    change _ = _*T t-_
    unfold T; push_cast; ring
  have hmono : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (dH ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dH (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dH (interior_subset ht)).deriv]
      have : 0 ≤ 2-m := by linarith [hm.2]
      have := Real.exp_pos (-t)
      positivity
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha.le
  have h₀ : H 0 = 0 := by simp [H,Y]
  have hg : ∫ x in (0 : ℝ)..a, f x = a*Real.exp (m*a)*N₀ a (m*a) := by
    have h₁ := halfKernel_eq_g_neg m a
    have h₂ := g_eq false m a
    simp only [tilt,Bool.false_eq_true,ite_false] at h₂
    rw [← h₂,← h₁]; rfl
  rw [h₀] at h
  change 0 ≤ Real.exp (m*a)*(Y a)^2/T a-∫ x in (0 : ℝ)..a, f x at h
  rw [hg,sub_nonneg,le_div_iff₀ (hT ha.le)] at h
  have hY := Y_pos ha
  have h₃ : a*N₀ a (m*a)*T a ≤ (Y a)^2 := le_of_mul_le_mul_left (by linarith) (Real.exp_pos (m*a))
  have e : 2*((1/2-excess a (m*a))/a)-m*ratio a (m*a) = ((Y a)^2-a*N₀ a (m*a)*T a)/(a*(Y a)^2) := by
    unfold excess ratio damp T; field_simp; ring
  rw [e]; exact div_nonneg (by linarith) (by positivity)

theorem cap_linear {m : ℝ} (hm : m ∈ Ioc 0 (1/2)) : chordRangeVarianceCap m ≤ (83/50-(58/25)*m)*m := by
  obtain ⟨h₀,h₁⟩ := hm
  unfold chordRangeVarianceCap chordRangeWidth
  split_ifs <;> nlinarith

theorem ktab_fits (last : Bool) {n₀ n₁ m₁ : ℕ} {m p : ℝ} (hm : 0 < m) (hm₁ : m ≤ (m₁ : ℝ)/16384) (hm₂ : m₁ ≤ 8192)
    (hp : CapFits n₀ n₁ m₁ m p) : KFits (ktab n₀ n₁ last) m₁ m (edge last m) (lowerEOriginVariance m (edge last m)) p := by
  have hr : (m₁ : ℝ) ≤ 8192 := by exact_mod_cast hm₂
  have hx : (m₁ : ℝ)/16384 ≤ 1/2 := by linarith
  have hmh : m ≤ 1/2 := hm₁.trans hx
  have hE := edge_mem last ⟨hm,hmh⟩
  have hc := hp.round hm₁
  have hs := hp.small
  cases last
  · refine ⟨?_,by linarith [hE.2.1.1],hE.1,?_,hs.trans (by norm_num),hc,hp.nonneg⟩
    · simp only [ktab,edge,IsDn,Bool.false_eq_true,ite_false]; push_cast; constructor <;> linarith
    · simp only [ktab,edge,Bool.false_eq_true,ite_false]
      have h := level_first hm.le hm₁ hx; push_cast; linarith
  · refine ⟨?_,by linarith [hE.2.1.1],hE.1,?_,hs.trans (by norm_num),hc,hp.nonneg⟩
    · simp only [ktab,edge,IsDn,ite_true]; push_cast; constructor <;> linarith
    · simp only [ktab,edge,ite_true]
      have h := level_last hm.le hm₁ hx; push_cast; linarith

/-- The two expressions at the tilt u = ma. -/
noncomputable def K₁v (m δ V p a : ℝ) : ℝ := K₁r m δ V p a (ratio a (m*a)) (excess a (m*a)) (grow a (m*a))
noncomputable def K₂v (m δ V p a : ℝ) : ℝ := K₂r m δ V p a (ratio a (m*a)) (excess a (m*a)) (grow a (m*a))

theorem grow_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < grow a u := mul_pos (mul_pos ha (Real.exp_pos _)) (N₀_pos ha u)
theorem excess_nonneg' {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ excess a u :=
  mul_nonneg (ratio_pos ha u).le (div_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (Y_pos ha).le)

section
variable {u v n₀ n₁ s t : ℕ} {a m p : ℝ}

theorem k₁_of_cover {T : KTest} (last : Bool) (eT : T = ktab n₀ n₁ last) (hv : v ≤ 8192)
    (hC : coverG k₁test false 24 s t u v [T] = true) (ht : t ≤ 16384) (hn : n₀+(n₁*v+16383)/16384 ≤ 524288)
    (ha : 0 < a) (ha₀ : (s : ℝ)/1024 ≤ a) (ha₁ : a ≤ (t : ℝ)/1024)
    (hm : m ∈ Ioc 0 (1/2)) (hu : (u : ℝ)/16384 ≤ m) (hmv : m ≤ (v : ℝ)/16384) (hp : 0 ≤ p)
    (hcap : 1048576*(1048576*p) ≤ (n₀+n₁*m)*(1048576-(n₀+n₁*m))) :
    0 ≤ K₁v m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  refine coverG_sound (top := v) (by omega) ha (t := ktab n₀ n₁ last) ?_ 24 hC ht ⟨ha₀,ha₁,hu,hmv,le_rfl⟩ (by simp [eT])
  intro a₀ a₁ m₀ m₁ B hA hE hc
  have hc' : CapFits n₀ n₁ m₁ m p :=
    ⟨le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA.le_top) _)) _) hn,hcap,hp⟩
  exact k₁test_sound ha hA hE ⟨hm.1.le,hm.2⟩ (ktab_fits last hm.1 hA.high (hA.le_top.trans hv) hc') hc

theorem k₂_of_cover {T : KTest} (last : Bool) (eT : T = ktab n₀ n₁ last) (hv : v ≤ 8192)
    (hC : coverG k₂test false 24 s t u v [T] = true) (ht : t ≤ 16384) (hn : n₀+(n₁*v+16383)/16384 ≤ 524288)
    (ha : 0 < a) (ha₀ : (s : ℝ)/1024 ≤ a) (ha₁ : a ≤ (t : ℝ)/1024)
    (hm : m ∈ Ioc 0 (1/2)) (hu : (u : ℝ)/16384 ≤ m) (hmv : m ≤ (v : ℝ)/16384) (hp : 0 ≤ p)
    (hcap : 1048576*(1048576*p) ≤ (n₀+n₁*m)*(1048576-(n₀+n₁*m))) :
    0 ≤ K₂v m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  refine coverG_sound (top := v) (by omega) ha (t := ktab n₀ n₁ last) ?_ 24 hC ht ⟨ha₀,ha₁,hu,hmv,le_rfl⟩ (by simp [eT])
  intro a₀ a₁ m₀ m₁ B hA hE hc
  have hc' : CapFits n₀ n₁ m₁ m p :=
    ⟨le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA.le_top) _)) _) hn,hcap,hp⟩
  exact k₂test_sound ha hA hE ⟨hm.1.le,hm.2⟩ (ratio_pos ha _) (grow_pos ha _).le (excess_nonneg' ha _) (slope_nonneg ha ⟨hm.1.le,hm.2⟩)
    (ktab_fits last hm.1 hA.high (hA.le_top.trans hv) hc') hc

/-- the covers between consecutive grid values -/
def Covers (T : KTest) (u v : ℕ) : List ℕ → Prop
  | s :: t :: l => coverG k₂test false 24 s t u v [T] = true ∧ t ≤ 16384 ∧ Covers T u v (t :: l)
  | _ => True

theorem k₂_of_covers {T : KTest} (last : Bool) (eT : T = ktab n₀ n₁ last) (hv : v ≤ 8192)
    (hn : n₀+(n₁*v+16383)/16384 ≤ 524288) (ha : 0 < a)
    (hm : m ∈ Ioc 0 (1/2)) (hu : (u : ℝ)/16384 ≤ m) (hmv : m ≤ (v : ℝ)/16384) (hp : 0 ≤ p)
    (hcap : 1048576*(1048576*p) ≤ (n₀+n₁*m)*(1048576-(n₀+n₁*m))) :
    ∀ (l : List ℕ) (s : ℕ), Covers T u v (s :: l) → l ≠ [] → (s : ℝ)/1024 ≤ a → a ≤ ((s :: l).getLast (by simp) : ℕ)/1024 →
      0 ≤ K₂v m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  intro l
  induction l with
  | nil => intro s _ h; exact absurd rfl h
  | cons t l ih =>
    intro s h _ hs ht
    obtain ⟨h₁,h₂,h₃⟩ := h
    rcases le_total a ((t : ℝ)/1024) with h' | h'
    · exact k₂_of_cover last eT hv h₁ h₂ hn ha hs h' hm hu hmv hp hcap
    · cases l with
      | nil => exact k₂_of_cover last eT hv h₁ h₂ hn ha hs (by simpa using ht) hm hu hmv hp hcap
      | cons r l => exact ih t h₃ (by simp) h' (by simpa using ht)

theorem weight_origin (ha : 0 < a) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p) (hp₂ : p ≤ 2*m) (ha₁ : a ≤ 1/4) :
    a*I a ≤ grow a (m*a)/(1+p*grow a (m*a))/(a*ratio a (m*a))/(1+p*grow a (m*a)) := by
  have hu : 0 ≤ m*a := (mul_pos hm.1 ha).le
  have hu₁ : m*a ≤ 1/8 := by nlinarith [hm.2]
  have hN := N₀_pos ha (m*a)
  have hI := I_pos ha
  have hg := grow_pos ha (m*a)
  have e₁ : 1+m*a ≤ Real.exp (m*a) := by linarith [Real.add_one_le_exp (m*a)]
  have e₂ : Real.exp (m*a) ≤ 8/7 := by
    have h := Real.add_one_le_exp (-(m*a))
    have h' : Real.exp (-(m*a))*Real.exp (m*a) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (m*a)]
  have h₁ : grow a (m*a) ≤ a/7 := by
    have h₂ := mul_le_mul e₂ (N₀_le_half ha hu) hN.le (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left h₂ ha.le
    unfold grow; nlinarith
  have h₂ : p*grow a (m*a) ≤ 2/7*(m*a) := by
    have := mul_le_mul hp₂ h₁ hg.le (by linarith [hm.1]); linarith
  have h₀ : 0 ≤ p*grow a (m*a) := mul_nonneg hp hg.le
  have hd : 0 < 1+p*grow a (m*a) := by linarith
  have h₃ : (1+p*grow a (m*a))^2 ≤ Real.exp (m*a) := by nlinarith
  have e : grow a (m*a)/(1+p*grow a (m*a))/(a*ratio a (m*a))/(1+p*grow a (m*a)) =
      a*I a*(Real.exp (m*a)/(1+p*grow a (m*a))^2) := by
    have hd' := hd.ne'
    generalize 1+p*grow a (m*a) = d at hd'
    have hN' := hN.ne'; have hI' := hI.ne'
    unfold grow; rw [ratio,Y_eq]
    generalize N₀ a (m*a) = n at hN'
    field_simp
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h₃)

theorem k₂_of_origin (hv : v ≤ 8192) (hC : coverG k₀test false 24 0 256 u v [()] = true)
    (ha : 0 < a) (ha₁ : a ≤ 1/4) (hm : m ∈ Ioc 0 (1/2)) (hu : (u : ℝ)/16384 ≤ m) (hmv : m ≤ (v : ℝ)/16384)
    (hp : 0 ≤ p) (hp₂ : p ≤ 2*m) :
    0 ≤ K₂v m (edge false m) (lowerEOriginVariance m (edge false m)) p a := by
  refine coverG_sound (top := v) (by omega) ha (t := ()) ?_ 24 hC (by norm_num)
    ⟨by push_cast; linarith,by push_cast; linarith,hu,hmv,le_rfl⟩ (by simp)
  intro a₀ a₁ m₀ m₁ B hA hE hc
  have hg := grow_pos ha (m*a)
  exact k₀test_sound ha hv hA ⟨hm.1.le,hm.2⟩
    (fun h => ⟨ratio_taylor ha h hm.1.le hm.2,excess_taylor ha h hm.1.le hm.2⟩) le_rfl (edge_mem false hm).1
    (by positivity) (weight_origin ha hm hp hp₂) hc
end

theorem k_edges {a m p : ℝ} (ha : 0 < a) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p) (hcap : p ≤ chordRangeVarianceCap m) (last : Bool) :
    0 ≤ K₁v m (edge last m) (lowerEOriginVariance m (edge last m)) p a ∧
    0 ≤ K₂v m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  have hl := hcap.trans (cap_linear hm)
  have hm₀ := hm.1; have hm₁ := hm.2
  rcases le_total 16 a with h16 | h16
  · have T := tailIn h16 hm hp
    have e : grow a (m*a)/(1+p*grow a (m*a)) =
        a*ratio a (m*a)*(grow a (m*a)/(1+p*grow a (m*a))/(a*ratio a (m*a))) := by
      exact (mul_div_cancel₀ _ T.rpos.ne').symm
    exact ⟨tail_K₁ h16 rfl T e hm last hl,
      tail_K₂ h16 rfl rfl T e hp (grow_pos ha _).le (slope_nonneg ha ⟨hm.1.le,hm.2⟩) hm last hl⟩
  have hp₂ : p ≤ 2*m := by nlinarith
  unfold chordRangeVarianceCap chordRangeWidth at hcap
  rcases le_or_gt m (7/64) with h | h
  · rw [ite_eq_left h,ite_eq_left (by linarith)] at hcap
    have hc : 1048576*(1048576*p) ≤ (((0 : ℕ) : ℝ)+((1740637 : ℕ) : ℝ)*m)*(1048576-(((0 : ℕ) : ℝ)+((1740637 : ℕ) : ℝ)*m)) := by
      push_cast; nlinarith
    have hu : ((0 : ℕ) : ℝ)/16384 ≤ m := by push_cast; linarith
    have hv : m ≤ ((1792 : ℕ) : ℝ)/16384 := by push_cast; linarith
    have h0 : ((0 : ℕ) : ℝ)/1024 ≤ a := by push_cast; linarith
    have h1 : a ≤ ((16384 : ℕ) : ℝ)/1024 := by push_cast; linarith
    cases last
    · refine ⟨k₁_of_cover false rfl (by norm_num) k1Cover0L le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,?_⟩
      rcases le_total a (1/4) with h4 | h4
      · exact k₂_of_origin (by norm_num) k₀Cover0 ha h4 hm hu hv hp hp₂
      · exact k₂_of_covers false rfl (by norm_num) (by norm_num) ha hm hu hv hp hc [384, 768, 2048, 16384] 256
          ⟨k2Cover0L256,by norm_num,⟨k2Cover0L384,by norm_num,⟨k2Cover0L768,by norm_num,⟨k2Cover0L2048,by norm_num,trivial⟩⟩⟩⟩ (by simp) (by push_cast; linarith) (by simp only [List.getLast]; push_cast; linarith)
    · exact ⟨k₁_of_cover true rfl (by norm_num) k1Cover0H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,
        k₂_of_cover true rfl (by norm_num) k2Cover0H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc⟩
  rw [ite_eq_right h.not_ge] at hcap
  rcases le_or_gt m (27/64) with h' | h'
  · rw [ite_eq_left h'] at hcap
    have hc : 1048576*(1048576*p) ≤ (((76547 : ℕ) : ℝ)+((1048576 : ℕ) : ℝ)*m)*(1048576-(((76547 : ℕ) : ℝ)+((1048576 : ℕ) : ℝ)*m)) := by
      push_cast; nlinarith
    have hu : ((1792 : ℕ) : ℝ)/16384 ≤ m := by push_cast; linarith
    have hv : m ≤ ((6912 : ℕ) : ℝ)/16384 := by push_cast; linarith
    have h0 : ((0 : ℕ) : ℝ)/1024 ≤ a := by push_cast; linarith
    have h1 : a ≤ ((16384 : ℕ) : ℝ)/1024 := by push_cast; linarith
    cases last
    · refine ⟨k₁_of_cover false rfl (by norm_num) k1Cover1L le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,?_⟩
      rcases le_total a (1/4) with h4 | h4
      · exact k₂_of_origin (by norm_num) k₀Cover1 ha h4 hm hu hv hp hp₂
      · exact k₂_of_covers false rfl (by norm_num) (by norm_num) ha hm hu hv hp hc [288, 320, 384, 512, 768, 1280, 2048, 3072, 4096, 16384] 256
          ⟨k2Cover1L256,by norm_num,⟨k2Cover1L288,by norm_num,⟨k2Cover1L320,by norm_num,⟨k2Cover1L384,by norm_num,⟨k2Cover1L512,by norm_num,⟨k2Cover1L768,by norm_num,⟨k2Cover1L1280,by norm_num,⟨k2Cover1L2048,by norm_num,⟨k2Cover1L3072,by norm_num,⟨k2Cover1L4096,by norm_num,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by simp) (by push_cast; linarith) (by simp only [List.getLast]; push_cast; linarith)
    · exact ⟨k₁_of_cover true rfl (by norm_num) k1Cover1H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,
        k₂_of_cover true rfl (by norm_num) k2Cover1H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc⟩
  · rw [ite_eq_right h'.not_ge] at hcap
    have hc : 1048576*(1048576*p) ≤ (((524288 : ℕ) : ℝ)+((0 : ℕ) : ℝ)*m)*(1048576-(((524288 : ℕ) : ℝ)+((0 : ℕ) : ℝ)*m)) := by
      push_cast; linarith
    have hu : ((6912 : ℕ) : ℝ)/16384 ≤ m := by push_cast; linarith
    have hv : m ≤ ((8192 : ℕ) : ℝ)/16384 := by push_cast; linarith
    have h0 : ((0 : ℕ) : ℝ)/1024 ≤ a := by push_cast; linarith
    have h1 : a ≤ ((16384 : ℕ) : ℝ)/1024 := by push_cast; linarith
    cases last
    · refine ⟨k₁_of_cover false rfl (by norm_num) k1Cover2L le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,?_⟩
      rcases le_total a (1/4) with h4 | h4
      · exact k₂_of_origin (by norm_num) k₀Cover2 ha h4 hm hu hv hp hp₂
      · exact k₂_of_covers false rfl (by norm_num) (by norm_num) ha hm hu hv hp hc [512, 16384] 256
          ⟨k2Cover2L256,by norm_num,⟨k2Cover2L512,by norm_num,trivial⟩⟩ (by simp) (by push_cast; linarith) (by simp only [List.getLast]; push_cast; linarith)
    · exact ⟨k₁_of_cover true rfl (by norm_num) k1Cover2H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc,
        k₂_of_cover true rfl (by norm_num) k2Cover2H le_rfl (by norm_num) ha h0 h1 hm hu hv hp hc⟩

end Chord.AnalyticKernel.MeanBox
