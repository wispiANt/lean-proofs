module

public import Harmonic.Rigidity
public import Harmonic.Limit

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

def rescale (w : ℂ → ℂ) (z : ℂ) := w z / deriv w 0
def B (h : ℂ → ℂ) := logDeriv (deriv h)

structure Normal (h g : ℂ → ℂ) (L M : ℝ) : Prop where
  good : Good h g
  b : bounded h g L
  w0 : dil h g 0 = 0
  d : ‖deriv (dil h g) 0‖ = M
  pos : 0 < M
  s : ∀ z ∈ D, speed h g z ≤ M
  o : ∀ z ∈ D, ‖ord h g z‖^2 ≤ 1+(L+M^2)/2
  q : 1323/12800*M^4 ≤ L
  small : L ≤ 1

variable {h g : ℂ → ℂ} {L M : ℝ}

theorem Good.speed_shrink (m : Good h g) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ < r) :
    speed (h ∘ shrink r) (g ∘ shrink r) (z/(r:ℂ)) =
      (1-‖z/(r:ℂ)‖^2)*r*‖deriv (dil h g) z‖ / (1-‖dil h g z‖^2) := by
  obtain ⟨hx,he⟩ := shrink_inv hz
  have p := shrink_pre hr hr'
  have e : dil (h ∘ shrink r) (g ∘ shrink r) =ᶠ[𝓝 (z/(r:ℂ))] dil h g ∘ shrink r :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) (fun _ ht => p.dilate m ht)
  unfold speed
  rw [e.deriv_eq, e.eq_of_nhds, deriv_comp _ (m.wa _ (p.maps hx)).differentiableAt
    (p.an _ hx).differentiableAt, Function.comp_apply, he, norm_mul, shrink_deriv, norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  ring

theorem normalize {s c : ℝ} (hs : s ∈ speeds L) (hp : 0 < s) (hl : 0 ≤ L)
    (hL : L ≤ s^4) (hc : 0 < c) (hc' : c < 1) :
    ∃ h g M, Normal h g L M ∧ c*s ≤ M := by
  obtain ⟨h,g,m,b,z,hz,rfl⟩ := hs
  have G : Good h g := ⟨m.hh,m.hg,m.hd,m.hw⟩
  have ht := ((scale_limit z).mul_const ‖deriv (dil h g) z‖).div_const (1-‖dil h g z‖^2)
  have hcs := mul_lt_of_lt_one_left hp hc'
  obtain ⟨r,h1,h2⟩ := ((ht.eventually (lt_mem_nhds hcs)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)))).exists
  have hr := (norm_nonneg z).trans_lt h2.1
  have E := G.extended hr h2.2
  have b' := (shrink_pre hr h2.2).bound G ((harmonicSchwarzianNorm_ball_le_iff hl).mp b)
  obtain ⟨M,hm,⟨x,hx,he⟩,hmax,hq⟩ := E.maximum b' hl
  have ha := hmax _ (shrink_inv h2.1).1
  rw [G.speed_shrink hr h2.2 h2.1] at ha
  have hM := h1.trans_le ha
  have hpos := (mul_pos hc hp).trans hM
  have hx' : x ∈ D := by
    rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with h | h
    · simp [speed,h] at he
      exact False.elim (hpos.ne he)
    exact mem_ball_zero_iff.mpr h
  obtain ⟨H,F,n,bn,hw,hs,_,heq,_⟩ := center E.good b' hx'
  have hd : ‖deriv (dil H F) 0‖ = M := by simpa [speed,hw] using hs.trans he
  refine ⟨H,F,M,⟨n,bn,hw,hd,hpos,?_,?_,hq,?_⟩,hM.le⟩
  · intro t ht
    obtain ⟨y,hy,hs',_⟩ := heq t ht
    exact hs'.trans_le (hmax y hy)
  · intro t ht
    obtain ⟨y,hy,_,ho⟩ := heq t ht
    rw [ho]
    exact E.order b' hl hmax y hy
  exact hL.trans (pow_le_one₀ hp.le (m.speed_le_one hz))

theorem Normal.ne (m : Normal h g L M) : deriv (dil h g) 0 ≠ 0 :=
  norm_ne_zero_iff.mp (m.d.trans_ne m.pos.ne')

theorem Normal.Mle (m : Normal h g L M) : M ≤ 1 := by
  have a := m.good.wa
  have H := TauCeti.norm_deriv_div_one_sub_norm_sq_le a.differentiableOn
    (fun x hx => mem_ball_zero_iff.mpr (m.good.hw _ hx)) origin
  simpa [m.w0,m.d] using H

theorem Normal.ua (m : Normal h g L M) : AnalyticOnNhd ℂ (rescale (dil h g)) D :=
  fun z hz => (m.good.wa z hz).div analyticAt_const m.ne

theorem Normal.ba (m : Normal h g L M) : AnalyticOnNhd ℂ (B h) D :=
  fun z hz => (m.good.hh z hz).deriv.deriv.div (m.good.hh z hz).deriv (m.good.hd z hz)

theorem Normal.jet (m : Normal h g L M) :
    rescale (dil h g) 0 = 0 ∧ deriv (rescale (dil h g)) 0 = 1 ∧
    deriv (deriv (rescale (dil h g))) 0 = 0 := by
  have he : deriv (rescale (dil h g)) = fun z => deriv (dil h g) z / deriv (dil h g) 0 :=
    by ext1 z; unfold rescale; rw [deriv_div_const]
  have hd : deriv (rescale (dil h g)) 0 = 1 := by rw [he]; exact div_self m.ne
  refine ⟨by simp [rescale,m.w0],hd,?_⟩
  apply (stationary (m.ua 0 origin).deriv.differentiableAt
    (M := 1) (by simpa using hd) ?_).deriv
  intro z hz
  rw [he,norm_div,m.d,← mul_div_assoc,div_le_one m.pos]
  exact m.good.simple m.s m.pos.le z hz

theorem Normal.db (m : Normal h g L M) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (dil h g) z‖ ≤ 2*M := by
  have H := m.good.simple m.s m.pos.le z (subD hz)
  have hn : 1/2 ≤ 1-‖z‖^2 := by nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]
  nlinarith [norm_nonneg (deriv (dil h g) z)]

theorem Normal.ub (m : Normal h g L M) {z : ℂ} (hz : z ∈ Ω) :
    ‖rescale (dil h g) z‖ ≤ 2 := by
  have hd (x : ℂ) (hx : x ∈ Ω) : ‖deriv (rescale (dil h g)) x‖ ≤ 2 := by
    unfold rescale
    rw [deriv_div_const,norm_div,m.d,div_le_iff₀ m.pos]
    exact m.db hx
  have H := (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (m.ua x (subD hx)).differentiableAt) hd oz hz
  rw [m.jet.1,sub_zero,sub_zero] at H
  linarith [mem_ball_zero_iff.mp hz]

theorem Normal.bb (m : Normal h g L M) {z : ℂ} (hz : z ∈ Ω) :
    ‖B h z‖ ≤ 20 := by
  have hZ := subD hz
  have hl := mem_ball_zero_iff.mp hz
  have hp : 1/2 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hw := norm_le_norm_of_mapsTo_ball m.good.wa.differentiableOn
    (fun x hx => mem_closedBall_zero_iff.mpr (m.good.hw _ hx).le) m.w0 (mem_ball_zero_iff.mp hZ)
  have hd : 1/2 ≤ 1-‖dil h g z‖^2 := by nlinarith [norm_nonneg (dil h g z)]
  have ho : ‖ord h g z‖ ≤ 2 := by
    nlinarith [m.o z hZ,m.small,m.Mle,m.pos]
  let P := harmonicPreSchwarzian (mapping h g) z
  have hP : ‖P‖ ≤ 12 := by
    have H := norm_add_le (ord h g z) (conj z)
    unfold ord at H
    rw [sub_add_cancel, norm_div, norm_mul, norm_ofNat, norm_conj,
      mul_comm z (conj z), TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one
        (mem_ball_zero_iff.mp hZ).le] at H
    change ‖harmonicPreSchwarzian (mapping h g) z‖ ≤ _
    unfold ord at ho
    rw [mul_comm z (conj z)] at ho
    nlinarith [norm_nonneg (harmonicPreSchwarzian (mapping h g) z)]
  have eq : B h z = P + conj (dil h g z)*deriv (dil h g) z/(1-(‖dil h g z‖:ℂ)^2) := by
    unfold P
    rw [harmonicPreSchwarzian_add_conj_eq (h := h) (g := g) (by rfl)
      (m.good.hh z hZ) (m.good.hg z hZ) (m.good.hd z hZ) (m.good.hw z hZ)]
    unfold B dil
    simp
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add hP ?_).trans (by norm_num : (12:ℝ)+8 ≤ 20))
  rw [norm_div,norm_mul,norm_conj,← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith),div_le_iff₀ (by linarith)]
  nlinarith [m.db hz, m.Mle, norm_nonneg (deriv (dil h g) z)]

end Harmonic
