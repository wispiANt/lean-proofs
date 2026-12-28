module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Joined.SmoothParts

@[expose] public section

/-! Functions with three derivatives below a weight, and the profiles used to cut the
partner score in §33.2. -/

open Window

namespace WindowMean

/-- `f` and its first three derivatives are at most `K W` at every point. -/
def Jet (K : ℝ) (W f : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ f₃ : ℝ → ℝ, ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧
    HasDerivAt f₂ (f₃ x) x ∧ |f x| ≤ K*W x ∧ |f₁ x| ≤ K*W x ∧ |f₂ x| ≤ K*W x ∧ |f₃ x| ≤ K*W x

theorem Jet.mono {K L : ℝ} {W V f : ℝ → ℝ} (h : Jet K W f) (hw : ∀ x, K*W x ≤ L*V x) :
    Jet L V f := by
  obtain ⟨f₁,f₂,f₃,h⟩ := h
  refine ⟨f₁,f₂,f₃,fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,b₀,b₁,b₂,b₃⟩ := h x
  exact ⟨h₁,h₂,h₃,b₀.trans (hw x),b₁.trans (hw x),b₂.trans (hw x),b₃.trans (hw x)⟩

theorem Jet.mul {K L : ℝ} {W V f g : ℝ → ℝ} (hf : Jet K W f) (hg : Jet L V g) :
    Jet (8*(K*L)) (fun x => W x*V x) (fun x => f x*g x) := by
  obtain ⟨f₁,f₂,f₃,hf⟩ := hf
  obtain ⟨g₁,g₂,g₃,hg⟩ := hg
  refine ⟨fun x => f₁ x*g x+f x*g₁ x,
    fun x => (f₂ x*g x+f₁ x*g₁ x)+(f₁ x*g₁ x+f x*g₂ x),
    fun x => ((f₃ x*g x+f₂ x*g₁ x)+(f₂ x*g₁ x+f₁ x*g₂ x))+
      ((f₂ x*g₁ x+f₁ x*g₂ x)+(f₁ x*g₂ x+f x*g₃ x)),fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,a₀,a₁,a₂,a₃⟩ := hf x
  obtain ⟨k₁,k₂,k₃,b₀,b₁,b₂,b₃⟩ := hg x
  have p {u v : ℝ} (hu : |u| ≤ K*W x) (hv : |v| ≤ L*V x) : |u*v| ≤ (K*L)*(W x*V x) := by
    rw [abs_mul]
    calc _ ≤ (K*W x)*(L*V x) := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
      _ = _ := by ring
  have hpos := (abs_nonneg _).trans (p a₀ b₀)
  refine ⟨h₁.mul k₁,(h₂.mul k₁).add (h₁.mul k₂),
    ((h₃.mul k₁).add (h₂.mul k₂)).add ((h₂.mul k₂).add (h₁.mul k₃)),?_,?_,?_,?_⟩
  · linarith [p a₀ b₀]
  · linarith [abs_add_le (f₁ x*g x) (f x*g₁ x),p a₁ b₀,p a₀ b₁]
  · refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith [abs_le.mp (p a₂ b₀),abs_le.mp (p a₁ b₁),abs_le.mp (p a₀ b₂)]
  · refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith [abs_le.mp (p a₃ b₀),abs_le.mp (p a₂ b₁),abs_le.mp (p a₁ b₂),abs_le.mp (p a₀ b₃)]

theorem Jet.affine {K : ℝ} {W f : ℝ → ℝ} (h : Jet K W f) (s t : ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hs : |s| ≤ M) : Jet (K*M^3) (fun x => W (s*x+t)) (fun x => f (s*x+t)) := by
  obtain ⟨f₁,f₂,f₃,h⟩ := h
  refine ⟨fun x => f₁ (s*x+t)*s,fun x => f₂ (s*x+t)*s*s,fun x => f₃ (s*x+t)*s*s*s,fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,b₀,b₁,b₂,b₃⟩ := h (s*x+t)
  have hd : HasDerivAt (fun x => s*x+t) s x := by
    simpa using ((hasDerivAt_id x).const_mul s).add_const t
  have hK := (abs_nonneg _).trans b₀
  have hM₂ : M ≤ M^3 := le_self_pow₀ hM (by norm_num)
  have hM₃ : M^2 ≤ M^3 := pow_le_pow_right₀ hM (by norm_num)
  have hs₀ := abs_nonneg s
  refine ⟨h₁.comp x hd,(h₂.comp x hd).mul_const s,((h₃.comp x hd).mul_const s).mul_const s,
    ?_,?_,?_,?_⟩
  · calc _ ≤ _ := b₀
      _ ≤ (K*W (s*x+t))*M^3 := le_mul_of_one_le_right hK (one_le_pow₀ hM)
      _ = _ := by ring
  · rw [abs_mul]
    calc _ ≤ (K*W (s*x+t))*M^3 := mul_le_mul b₁ (hs.trans hM₂) hs₀ hK
      _ = _ := by ring
  · have e : |f₂ (s*x+t)*s*s| = |f₂ (s*x+t)| * |s|^2 := by rw [abs_mul,abs_mul]; ring
    calc _ = _ := e
      _ ≤ (K*W (s*x+t))*M^3 := mul_le_mul b₂ ((pow_le_pow_left₀ hs₀ hs 2).trans hM₃)
          (by positivity) hK
      _ = _ := by ring
  · have e : |f₃ (s*x+t)*s*s*s| = |f₃ (s*x+t)| * |s|^3 := by
      rw [abs_mul,abs_mul,abs_mul]; ring
    calc _ = _ := e
      _ ≤ (K*W (s*x+t))*M^3 := mul_le_mul b₃ (pow_le_pow_left₀ hs₀ hs 3) (by positivity) hK
      _ = _ := by ring

theorem Jet.const (c : ℝ) : Jet |c| (fun _ => 1) (fun _ => c) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun x => ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,
    hasDerivAt_const _ _,by simp,by simp,by simp,by simp⟩⟩

/-- After division by a common bound the function is a test for the replacement of scores. -/
theorem Jet.test {K M : ℝ} {W f : ℝ → ℝ} (h : Jet K W f) (hM : 0 < M) (hK : ∀ x, K*W x ≤ M) :
    SmoothTest (fun x => f x/M) ∧ LipschitzWith 1 (fun x => f x/M) := by
  obtain ⟨f₁,f₂,f₃,h⟩ := h
  have hb {u : ℝ} (x : ℝ) (hu : |u| ≤ K*W x) : |u/M| ≤ 1 := by
    rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hu.trans (hK x)
  constructor
  · refine ⟨fun x => f₁ x/M,fun x => f₂ x/M,fun x => f₃ x/M,fun x => ?_⟩
    obtain ⟨h₁,h₂,h₃,b₀,b₁,b₂,b₃⟩ := h x
    exact ⟨h₁.div_const _,h₂.div_const _,h₃.div_const _,hb x b₂,hb x b₃⟩
  · refine lipschitzWith_of_nnNorm_deriv_le (fun x => ((h x).1.div_const M).differentiableAt)
      fun x => ?_
    rw [((h x).1.div_const M).deriv,← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs]
    exact hb x (h x).2.2.2.2.1

theorem Jet.continuous {K : ℝ} {W f : ℝ → ℝ} (h : Jet K W f) : Continuous f := by
  obtain ⟨f₁,f₂,f₃,h⟩ := h
  exact continuous_iff_continuousAt.mpr fun x => (h x).1.continuousAt

theorem Jet.bound {K : ℝ} {W f : ℝ → ℝ} (h : Jet K W f) (x : ℝ) : |f x| ≤ K*W x := by
  obtain ⟨f₁,f₂,f₃,h⟩ := h
  exact (h x).2.2.2.1

/-- The inner profile: one on `[-2,2]` and zero outside `[-3,3]`. -/
theorem exists_profile : ∃ (θ : ℝ → ℝ) (D : ℝ), 1 ≤ D ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    (∀ x, |x| ≤ 2 → θ x = 1) ∧ (∀ x, 3 ≤ |x| → θ x = 0) ∧
    Jet D (fun x => if |x| ≤ 3 then 1 else 0) θ ∧ Jet D (fun _ => 1) (fun x => 1-θ x) := by
  let f : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  have hs : ContDiff ℝ 3 (f : ℝ → ℝ) := f.contDiff
  have hz (x : ℝ) (hx : 3 ≤ |x|) : f x = 0 := f.zero_of_le_dist (by simpa using hx)
  have hzero (n : ℕ) (x : ℝ) (hx : 3 < |x|) : iteratedDeriv n f x = 0 := by
    have : (f : ℝ → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y := (3:ℝ))) continuous_abs).mem_nhds hx] with y hy
      exact hz y (le_of_lt hy)
    rw [this.iteratedDeriv_eq]
    simp
  have hb (n : ℕ) (hn : n ≤ 3) : ∃ C, ∀ x, |iteratedDeriv n f x| ≤ C := by
    have hc : Continuous (iteratedDeriv n f) := hs.continuous_iteratedDeriv n (by exact_mod_cast hn)
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : |x| ≤ 3
    · exact (hC x (abs_le.mp hx)).trans (le_max_left _ _)
    · rw [hzero n x (not_le.mp hx)]; simp
  choose! C hC using hb
  let D := 1+|C 0|+|C 1|+|C 2|+|C 3|
  have hD : 1 ≤ D := by
    simp only [D]
    linarith [abs_nonneg (C 0),abs_nonneg (C 1),abs_nonneg (C 2),abs_nonneg (C 3)]
  have hCD (n : ℕ) (hn : n ≤ 3) : C n ≤ D := by
    refine (le_abs_self _).trans ?_
    simp only [D]
    interval_cases n <;>
      linarith [abs_nonneg (C 0),abs_nonneg (C 1),abs_nonneg (C 2),abs_nonneg (C 3)]
  have hd (n : ℕ) (hn : n < 3) (x : ℝ) :
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((hs.differentiable_iteratedDeriv n (by exact_mod_cast hn)) x).hasDerivAt
  have hbd (n : ℕ) (hn : n ≤ 3) (x : ℝ) :
      |iteratedDeriv n f x| ≤ D*(if |x| ≤ 3 then 1 else 0) := by
    split_ifs with hx
    · rw [mul_one]; exact (hC n hn x).trans (hCD n hn)
    · rw [hzero n x (not_le.mp hx)]; simp
  have hle (x : ℝ) : D*(if |x| ≤ 3 then 1 else 0) ≤ D*1 :=
    mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by linarith)
  have h01 (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 := ⟨f.nonneg,f.le_one⟩
  refine ⟨f,D,hD,h01,fun x hx => f.one_of_mem_closedBall (by simpa using hx),hz,
    ⟨iteratedDeriv 1 f,iteratedDeriv 2 f,iteratedDeriv 3 f,fun x => ⟨?_,hd 1 (by norm_num) x,
      hd 2 (by norm_num) x,?_,hbd 1 (by norm_num) x,hbd 2 (by norm_num) x,hbd 3 le_rfl x⟩⟩,
    ⟨fun x => -iteratedDeriv 1 f x,fun x => -iteratedDeriv 2 f x,fun x => -iteratedDeriv 3 f x,
      fun x => ⟨?_,(hd 1 (by norm_num) x).neg,(hd 2 (by norm_num) x).neg,?_,?_,?_,?_⟩⟩⟩
  · simpa using hd 0 (by norm_num) x
  · simpa using hbd 0 (by norm_num) x
  · simpa using (hd 0 (by norm_num) x).const_sub 1
  · rw [mul_one,abs_le]; constructor <;> linarith [(h01 x).1,(h01 x).2]
  · rw [abs_neg]; exact (hbd 1 (by norm_num) x).trans (hle x)
  · rw [abs_neg]; exact (hbd 2 (by norm_num) x).trans (hle x)
  · rw [abs_neg]; exact (hbd 3 le_rfl x).trans (hle x)

/-- A Gaussian factor, with half of its exponent kept as weight. -/
theorem gauss_jet {Q : ℝ} (hQ : 1 ≤ Q) : ∀ q : ℝ, 0 ≤ q → q ≤ Q →
    Jet (100*Q^3) (fun t => Real.exp (-(q*t^2)/4)) (fun t => Real.exp (-(q*t^2)/2)) := by
  intro q hq hqQ
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(q*t^2)/2))
      (Real.exp (-(q*t^2)/2)*(-(q*t))) t := by
    have : HasDerivAt (fun t : ℝ => -(q*t^2)/2) (-(q*t)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul q).neg).div_const 2
      convert this using 1
      simp; ring
    exact this.exp
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ => -(q*t)) (-q) t := by
    have := ((hasDerivAt_id t).const_mul q).neg
    convert this using 1
    · funext y; simp
    · simp
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => -(q*t)*(-(q*t))+(-q)) (2*(q*q*t)) t := by
    have := ((hl t).mul (hl t)).add_const (-q)
    convert this using 1
    ring
  refine ⟨fun t => Real.exp (-(q*t^2)/2)*(-(q*t)),
    fun t => Real.exp (-(q*t^2)/2)*(-(q*t)*(-(q*t))+(-q)),
    fun t => Real.exp (-(q*t^2)/2)*(-(q*t)*(-(q*t)*(-(q*t))+(-q))+2*(q*q*t)),fun t => ?_⟩
  have e : Real.exp (-(q*t^2)/2) = Real.exp (-(q*t^2)/4)*Real.exp (-(q*t^2)/4) := by
    rw [← Real.exp_add]; ring_nf
  set E := Real.exp (-(q*t^2)/4) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  set z := q*t^2 with hz
  have hz₀ : 0 ≤ z := by positivity
  have hQ₂ : Q ≤ Q^3 := le_self_pow₀ hQ (by norm_num)
  have hQ₃ : Q^2 ≤ Q^3 := pow_le_pow_right₀ hQ (by norm_num)
  have hQ₀ : 0 < Q := by linarith
  have hexp : E*(1+z/4+z^2/32) ≤ 1 := by
    have h₁ := Real.quadratic_le_exp_of_nonneg (x := z/4) (by positivity)
    have h₂ : E*Real.exp (z/4) = 1 := by rw [hE,← Real.exp_add]; ring_nf; simp
    calc _ ≤ E*Real.exp (z/4) := by gcongr; linarith
      _ = 1 := h₂
  have hbd {u : ℝ} (hu : |u| ≤ 100*Q^3*(1+z/4+z^2/32)) : |E*E*u| ≤ 100*Q^3*E := by
    rw [abs_mul,abs_of_pos (mul_pos hE₀ hE₀)]
    calc E*E*|u| ≤ E*E*(100*Q^3*(1+z/4+z^2/32)) := by gcongr
      _ = 100*Q^3*E*(E*(1+z/4+z^2/32)) := by ring
      _ ≤ 100*Q^3*E*1 := by gcongr
      _ = _ := mul_one _
  have hlin : |q*t| ≤ Q*(1+z) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (q*t)^2 = q*z := by rw [hz]; ring
    rw [this]
    have h₁ : q*z ≤ Q*z := by gcongr
    have h₂ : Q*z ≤ Q^2*z := by gcongr; nlinarith
    nlinarith [mul_nonneg (sq_nonneg Q) hz₀,mul_nonneg (sq_nonneg Q) (sq_nonneg z),sq_nonneg Q]
  have hsq : -(q*t)*(-(q*t)) = q*z := by rw [hz]; ring
  refine ⟨hd t,?_,?_,?_,?_,?_,?_⟩
  · have := (hd t).mul (hl t)
    convert this using 1
    ring
  · have := (hd t).mul (hp t)
    convert this using 1
    ring
  · rw [abs_of_pos (Real.exp_pos _),e]
    have h₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ : 1 ≤ 100*Q^3 := by nlinarith [one_le_pow₀ hQ (n := 3)]
    calc E*E ≤ 1*E := by gcongr
      _ ≤ _ := by gcongr
  · change |Real.exp (-z/2)*_| ≤ 100*Q^3*E
    rw [e]
    refine hbd ?_
    rw [abs_neg]
    refine hlin.trans ?_
    have : Q*(1+z) ≤ Q^3*(1+z) := by gcongr
    nlinarith [mul_nonneg (by positivity : 0 ≤ Q^3) hz₀,mul_nonneg (by positivity : 0 ≤ Q^3) (sq_nonneg z)]
  · change |Real.exp (-z/2)*_| ≤ 100*Q^3*E
    rw [e]
    refine hbd ?_
    rw [hsq]
    have h₁ : |q*z+(-q)| ≤ Q*(1+z) := by
      have := mul_le_mul_of_nonneg_right hqQ hz₀
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hq hz₀]
    refine h₁.trans ?_
    have : Q*(1+z) ≤ Q^3*(1+z) := by gcongr
    nlinarith [mul_nonneg (by positivity : 0 ≤ Q^3) hz₀,mul_nonneg (by positivity : 0 ≤ Q^3) (sq_nonneg z)]
  · change |Real.exp (-z/2)*_| ≤ 100*Q^3*E
    rw [e]
    refine hbd ?_
    have e₂ : -(q*t)*(-(q*t)*(-(q*t))+(-q))+2*(q*q*t) = (q*t)*(3*q-q*z) := by rw [hz]; ring
    rw [e₂,abs_mul]
    have h₁ : |3*q-q*z| ≤ 3*Q*(1+z) := by
      have := mul_le_mul_of_nonneg_right hqQ hz₀
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hq hz₀,mul_nonneg hQ₀.le hz₀]
    calc _ ≤ (Q*(1+z))*(3*Q*(1+z)) := mul_le_mul hlin h₁ (abs_nonneg _) (by positivity)
      _ = 3*Q^2*(1+z)^2 := by ring
      _ ≤ 3*Q^3*(1+z)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ Q^3) hz₀,
          mul_nonneg (by positivity : 0 ≤ Q^3) (sq_nonneg z),(by positivity : 0 ≤ Q^3)]

end WindowMean
