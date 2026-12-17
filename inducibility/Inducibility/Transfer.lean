module

public import Inducibility.Balanced
public import Inducibility.Symm
public import Inducibility.Tail
public import Inducibility.Support
public import Inducibility.Spectral
public import Inducibility.Loss

@[expose] public section
noncomputable section
namespace Inducibility
open Finset Filter Topology Scalar
open scoped Classical
variable {α : Type} [Fintype α] {t q : ℕ} {x K : ℝ}

lemma sym_bound (M : Model α) (t : ℕ) (μ : ℝ) :
    ∃ q : ℕ, 0 < q ∧ M.S t + μ * M.B t ≤ F t (1/(q:ℝ)) + μ * G t (1/(q:ℝ)) := by
  obtain ⟨N,hl,hi,hu⟩ := M.symmetrize t μ
  obtain ⟨q,hq,h⟩ := N.uniform_formula hi hu
  exact ⟨q,hq,by simpa only [Model.S,Model.B,h,baseline] using hl⟩

lemma unrestricted (M : Model α) (ht : 8 ≤ t) (ho : Opt t x) : M.S t ≤ F t x := by
  obtain ⟨q,hq,h⟩ := sym_bound M t 0
  simp only [zero_mul,add_zero] at h
  refine h.trans ?_
  by_cases hq' : t-2 ≤ q
  · exact ho.max ⟨by positivity,one_div_le_one_div_of_le (by
      exact_mod_cast (show 0 < t-2 by omega)) (by exact_mod_cast hq')⟩
  · have hq0 : (q:ℝ) ≠ 0 := by positivity
    have hz : F t (1/(q:ℝ)) = 0 := by
      unfold F
      rw [prod_eq_zero (mem_range.mpr (show q < t-1 by omega)) (by field_simp; ring), mul_zero]
    rw [hz]
    exact (Fpos (by omega) ho.mem).le

lemma B_upper {β : ℕ → Type} [∀ i, Fintype (β i)] (M : ∀ i, Model (β i))
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun i => (M i).S (t i)) atTop (𝓝 (Real.exp (-1))))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, (M i).B (t i) ≤ Real.exp (-1) + ε := by
  obtain ⟨μ,hμ,_,h⟩ := tilt_eventually (half_pos he)
  have hl : Real.exp (-1) - μ*(ε/2) < Real.exp (-1) := sub_lt_self _ (by positivity)
  filter_upwards [ht.eventually h,ht.eventually (eventually_ge_atTop 3),
    hs.eventually (lt_mem_nhds hl)] with i hi hi' hi''
  obtain ⟨q,hq,hb⟩ := sym_bound (M i) (t i) μ
  apply le_of_mul_le_mul_left _ hμ
  change Real.exp (-1) - μ*(ε/2) < (M i).S (t i) at hi''
  linarith only [hi'', hb.trans ((tilt hi' hq hμ.le).trans hi)]

structure Window (t : ℕ) (K x : ℝ) (q : ℕ) : Prop where
  large : 8 ≤ t
  opt : Opt t x
  low : 1/x + 1 ≤ q
  high : (q:ℝ) ≤ 1/x + K

namespace Window

lemma pos (h : Window t K x q) : 0 < (q:ℝ) := by
  linarith [one_div_pos.mpr h.opt.mem.1,h.low]

lemma lower (h : Window t K x q) : (t:ℝ)^2 / 4 ≤ 1/x := by
  have ht := h.large
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast ht
  exact le_trans (by nlinarith [m_formula (show 3 ≤ t by omega)])
    (location (by omega) h.opt).1

lemma inv_bounds (h : Window t K x q) {p : ℝ} (hp : 0 < p) (hn : |1/p-q| ≤ 1/2) :
    p ≤ x ∧ 1/x ≤ 1/p ∧ 1/p ≤ 1/x + K + 1 := by
  have a : 1/x ≤ 1/p := by linarith [h.low,(abs_le.mp hn).1]
  exact ⟨(one_div_le_one_div h.opt.mem.1 hp).mp a,a,by linarith [h.high,(abs_le.mp hn).2]⟩

lemma dist (h : Window t K x q) {p : ℝ} (hp : 0 < p) (hn : |1/p-q| ≤ 1/2) :
    |p-1/(q:ℝ)| ≤ 8/(t:ℝ)^4 := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by have := h.large; omega)
  have hq := h.pos
  have hu : p ≤ 4/(t:ℝ)^2 := by
    have l := h.lower.trans (h.inv_bounds hp hn).2.1
    rw [le_div_iff₀ hp] at l
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hw : 1/(q:ℝ) ≤ 4/(t:ℝ)^2 := by
    rw [div_le_div_iff₀ hq (by positivity)]
    linarith [h.lower,h.low]
  calc
    _ = |1/p-q| * p * (1/(q:ℝ)) := by
      have he : (1/p-q)*p*(1/(q:ℝ)) = 1/q-p := by field_simp
      simpa only [abs_mul, abs_of_pos hp, abs_of_pos (one_div_pos.mpr hq), abs_sub_comm (1/(q:ℝ)) p] using (congrArg abs he).symm
    _ ≤ 1/2 * (4/(t:ℝ)^2) * (4/(t:ℝ)^2) := by gcongr
    _ = _ := by field_simp; ring

def C (K : ℝ) := 64*K^2+8

lemma near (h : Window t K x q) (M : Model α) (hp : 0 < M.p)
    (hn : |1/M.p-q| < 1/4) (hv : F t (1/(q:ℝ)) - |M.p-1/q| < M.S t) :
    F t x - M.S t ≤ C K / (t:ℝ)^4 := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by have := h.large; omega)
  have hq := h.pos
  have hy := one_div_le_one_div_of_le (one_div_pos.mpr h.opt.mem.1)
    (show 1/x ≤ q by linarith [h.low])
  rw [one_div_one_div] at hy
  have hg := gap h.large h.opt (one_div_pos.mpr hq) hy
  rw [one_div_one_div] at hg
  have hl : 64 * ((q:ℝ)-1/x)^2 / (t:ℝ)^4 ≤ 64*K^2 / (t:ℝ)^4 := by
    have : 0 ≤ (q:ℝ)-1/x := by linarith [h.low]
    have : (q:ℝ)-1/x ≤ K := by linarith [h.high]
    gcongr
  rw [C,add_div]
  linarith only [hg.trans hl,hv,h.dist hp (by linarith)]


lemma improve (h : Window t K x q) (hk : K ≤ t) (ha : 16*C K ≤ Real.sqrt t)
    (M : Model α) (hp : 0 < M.p) (hn : |1/M.p-q| < 1/4)
    (hv : F t (1/(q:ℝ)) - |M.p-1/q| < M.S t) :
    ∃ N : Model α, 0 < N.p ∧ |1/N.p-q| ≤ 1/2 ∧
    F t x - N.S t ≤ C K / (t:ℝ)^4 ∧ F t (1/(q:ℝ)) - |N.p-1/q| < N.S t ∧
    ∀ v, 0 < N.w v → (t:ℝ) * (N.S t - (N.h t v).2) ≤ 2*Real.sqrt t := by
  have ht := h.large
  have h8 : (8:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hc : 0 < C K := by unfold C; positivity
  have h2 : 2 ≤ Real.sqrt t := by unfold C at ha; nlinarith [sq_nonneg K]
  obtain ⟨N,_,hg,hd,ho⟩ := Cutoff.improve M t (Real.sqrt t) (Real.sqrt_nonneg _)
  have hr : 0 ≤ Cutoff.cost N.w M.w := sum_nonneg fun _ _ => abs_nonneg _
  have hb := h.near M hp hn hv
  have hg' : |N.p-M.p| ≤ N.S t - M.S t := by
    linarith only [hd,hg,mul_le_mul_of_nonneg_right h2 hr]
  have hd' : |N.p-M.p| ≤ 1/(8*(t:ℝ)^4) := by
    have a : 16*C K * Cutoff.cost N.w M.w ≤ C K / (t:ℝ)^4 := by
      linarith only [mul_le_mul_of_nonneg_right ha hr,hg,unrestricted N ht h.opt,hb]
    have b : 8*C K * |N.p-M.p| ≤ C K / (t:ℝ)^4 := by
      linarith only [a,mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*C K by positivity)]
    rw [le_div_iff₀ (by positivity)] at b ⊢
    apply le_of_mul_le_mul_left _ hc
    linarith only [b]
  have hlow : 1 ≤ M.p*(t:ℝ)^2 := by
    have hu : 1/M.p ≤ (t:ℝ)^2 := by
      nlinarith [h.high,(abs_lt.mp hn).2,(location (by omega) h.opt).2,
        m_formula (show 3 ≤ t by omega)]
    rwa [div_le_iff₀ hp,mul_comm] at hu
  have hnlow : 1/2 ≤ N.p*(t:ℝ)^2 := by
    have hh : 1/(8*(t:ℝ)^4) ≤ 1/(2*(t:ℝ)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [show (t:ℝ)^4 = ((t:ℝ)^2)^2 by ring,show 1 ≤ (t:ℝ)^2 by nlinarith]
    have hl := (abs_le.mp (hd'.trans hh)).1
    rw [neg_le,le_div_iff₀ (by positivity)] at hl
    linarith only [hl,hlow]
  have hn0 : 0 < N.p := pos_of_mul_pos_left (by linarith only [hnlow] :
      0 < N.p*(t:ℝ)^2) (by positivity)
  have hd'' : |1/N.p-1/M.p| ≤ 1/4 := by
    rw [div_sub_div _ _ hn0.ne' hp.ne',one_mul,mul_one, abs_div, abs_of_pos (mul_pos hn0 hp),
      abs_sub_comm,div_le_iff₀ (by positivity)]
    refine hd'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hnlow hlow (by norm_num) (by positivity)]
  refine ⟨N,hn0,?_,?_,?_,ho⟩
  · linarith only [abs_sub_le (1/N.p) (1/M.p) (q:ℝ),hd'',hn]
  · linarith only [hb,hg',abs_nonneg (N.p-M.p)]
  · linarith only [hv,hg',abs_sub_le M.p N.p (1/(q:ℝ)),abs_sub_comm M.p N.p]

lemma absorb (h : Window t K x q) (M : Model α) {Δ : ℝ}
    (hp : 0 < M.p) (hn : |1/M.p-q| ≤ 1/2) (hdeg : ∀ v, M.d v ≤ Δ)
    (hp' : 1 ≤ (t:ℝ)^2*M.p) (hd : 7200*(4*K+1)*((t:ℝ)*Δ) ≤ 1)
    (hl : M.S t ≤ F t M.p - (1/100)*(t:ℝ)^3*M.R) :
    M.S t ≤ F t (1/(q:ℝ)) - |M.p-1/q| := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by have := h.large; omega)
  have hK : 0 < 4*K+1 := by linarith [h.high,h.low]
  have hq := h.pos
  have hr : 0 ≤ M.R := add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (M.pos i) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (M.pos i) (M.wedge_pos _))
  have hrnd := M.spectral_rounding (q := q) (by exact_mod_cast hq) hp hdeg hn
  have hs := local_bound h.large h.opt h.low h.high hp hn
  have h1 : 1 ≤ (M.p*(t:ℝ)^2)^3 := one_le_pow₀ (by rwa [mul_comm])
  have h2 : 1 ≤ 4*(q:ℝ)*M.p^3*(t:ℝ)^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^2 by positivity)
    have a : (t:ℝ)^2 ≤ 4*q := by linarith [h.low,h.lower]
    linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ M.p^3*(t:ℝ)^6 by positivity), mul_le_mul_of_nonneg_right h1 (sq_nonneg (t:ℝ))]
  have he : (4*K+1)*|M.p-1/q| ≤ (1/100)*(t:ℝ)^3*M.R := by
    refine (mul_le_mul_of_nonneg_left hrnd hK.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_right (hd.trans h2) hr]
  linarith only [hl,hs,he]

lemma mean_limit {t q : ℕ → ℕ} {x p : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (h : ∀ i, Window (t i) K (x i) (q i))
    (hp : ∀ i, 0 < p i) (hn : ∀ i, |1/p i-q i| ≤ 1/2) :
    Tendsto (fun i => (t i:ℝ)^2*p i) atTop (𝓝 2) := by
  have ho := opt_limit ht (p := x) (Eventually.of_forall fun i => (h i).opt)
  have hi := ho.inv₀ (by norm_num)
  have hz := ((inv_n ht).pow 2).const_mul (K+1)
  norm_num at hz
  have hu := hi.add hz
  rw [add_zero] at hu
  have hh : Tendsto (fun i => ((t i:ℝ)^2*p i)⁻¹) atTop (𝓝 (2:ℝ)⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hi hu (fun i => ?_) (fun i => ?_)
    · have a := ((h i).inv_bounds (hp i) (hn i)).2.1
      simpa [one_div, mul_inv] using mul_le_mul_of_nonneg_right a
        (show 0 ≤ ((t i:ℝ)^2)⁻¹ by positivity)
    · have a := ((h i).inv_bounds (hp i) (hn i)).2.2
      simp only [mul_inv]
      rw [one_div,one_div] at a
      linarith only [mul_le_mul_of_nonneg_left a (inv_nonneg.mpr (sq_nonneg (t i:ℝ)))]
  simpa using hh.inv₀ (by norm_num)

end Window
end Inducibility
