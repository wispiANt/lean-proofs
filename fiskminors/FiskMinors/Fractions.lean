module
public import FiskMinors.Defs

@[expose] public noncomputable section
open Polynomial
namespace Fisk

theorem pencil_iff_im_div_nonpos {f g : P}
    (hf : ∀ x : ℂ, 0 < x.im → val f x ≠ 0) :
    Pencil f g ↔ ∀ x : ℂ, 0 < x.im → (val g x / val f x).im ≤ 0 := by
  constructor
  · intro hp x hx
    by_contra! h
    have hn : val g x / val f x ≠ 0 := by
      intro e
      simp [e] at h
    have hg : val g x ≠ 0 := fun e => hn (by rw [e, zero_div])
    apply hp x (-(val g x / val f x)⁻¹) hx
    · rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos h (Complex.normSq_pos.mpr hn)
    · rw [inv_div, neg_mul, div_mul_cancel₀ _ hg, add_neg_cancel]
  · intro h x y hx hy he
    have hy' : y ≠ 0 := by
      intro e
      simp [e] at hy
    have e : val g x / val f x = -y⁻¹ := by
      rw [div_eq_iff (hf x hx), neg_mul, ← neg_inj, neg_neg]
      apply (mul_right_inj' hy').mp
      rw [mul_inv_cancel_left₀ hy']
      linear_combination -he
    specialize h x hx
    rw [e, Complex.neg_im, Complex.inv_im, neg_div, neg_neg] at h
    exact (div_pos hy (Complex.normSq_pos.mpr hy')).not_ge h

theorem Good.pencil_iff {f g : P} (hf : Good f) :
    Pencil f g ↔ ∀ x : ℂ, 0 < x.im → (val g x / val f x).im ≤ 0 :=
  pencil_iff_im_div_nonpos fun x hx he => hx.ne' (hf.2 x he).1

open Filter Topology
open scoped Real

/-- The first nonzero term of a function mapping the upper half-plane to
itself at a real zero must be linear with positive real coefficient. -/
theorem linear_of_upper {m : ℕ} (hm : 0 < m) {F : ℂ → ℂ} {a : ℝ}
    (hc : ContinuousAt F 0) (ha : F 0 = a) (hne : a ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (z ^ m * F z).im) :
    m = 1 ∧ 0 < a := by
  have ray (θ : ℝ) (hθ : 0 < θ) (hp : θ < π) : 0 ≤ Real.sin (m * θ) * a := by
    let u := Complex.exp (θ * Complex.I)
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
        (s := Set.Ioi 0) |>.tendsto.mul_const u
    have hl := Complex.continuous_im.continuousAt.tendsto.comp
      ((hc.tendsto.comp ht).const_mul (u ^ m))
    have hb : 0 ≤ (u ^ m * F 0).im := by
      apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have htu : 0 < ((t : ℂ) * u).im := by
        simp only [u, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ hp)
      specialize h _ htu
      rw [mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, add_zero] at h
      exact nonneg_of_mul_nonneg_right h (pow_pos ht _)
    have hu : u ^ m = Complex.exp ((↑((m : ℝ) * θ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
    simpa only [hu, ha, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im] using hb
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := by positivity
  have hπ := Real.pi_pos
  have hap : 0 < a := by
    have hi := ray ((π / 2) / m) (by positivity)
      ((div_lt_iff₀ hmp).mpr (by nlinarith))
    rw [mul_div_cancel₀ _ hmp.ne', Real.sin_pi_div_two, one_mul] at hi
    exact hi.lt_of_ne hne.symm
  refine ⟨?_, hap⟩
  by_contra hn
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hi := ray ((π / 2 + π) / m) (by positivity)
    ((div_lt_iff₀ hmp).mpr (by nlinarith))
  rw [mul_div_cancel₀ _ hmp.ne', Real.sin_add_pi, Real.sin_pi_div_two] at hi
  linarith

private theorem val_real_frac (p : P) (x : ℝ) : val p x = ↑(p.eval x) :=
  eval₂_at_apply Complex.ofRealHom x

private theorem val_cont_frac (p : P) : Continuous (val p) :=
  p.continuous_eval₂ Complex.ofRealHom

theorem im_div_nonneg_swap {f g : P}
    (h : ∀ z : ℂ, 0 < z.im → (val g z / val f z).im ≤ 0)
    (z : ℂ) (hz : 0 < z.im) : 0 ≤ (val f z / val g z).im := by
  rw [← inv_div, Complex.inv_im]
  exact div_nonneg (neg_nonneg.mpr (h _ hz)) (Complex.normSq_nonneg _)

theorem simple_pole {f g : P} (hf : f ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → (val g z / val f z).im ≤ 0)
    {x : ℝ} (hx : f.IsRoot x) (hg : g.eval x ≠ 0) :
    ∃ p : P, f = (X - C x) * p ∧ 0 < g.eval x / p.eval x := by
  obtain ⟨p, he, hp⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf x
  rw [dvd_iff_isRoot] at hp
  change p.eval x ≠ 0 at hp
  let F := fun z : ℂ => val p (x + z) / val g (x + z)
  have hc (q : P) : ContinuousAt (fun z : ℂ => val q (x + z)) 0 :=
    ((val_cont_frac q).comp (continuous_const.add continuous_id)).continuousAt
  have hF : ContinuousAt F 0 :=
    (hc p).div (hc g) (by simpa [val_real_frac] using hg)
  have h0 : F 0 = ((p.eval x / g.eval x : ℝ) : ℂ) := by simp [F, val_real_frac]
  have hr := linear_of_upper ((rootMultiplicity_pos hf).mpr hx) hF h0 (div_ne_zero hp hg)
  have ht : ∀ z : ℂ, 0 < z.im → 0 ≤ (z ^ rootMultiplicity x f * F z).im := by
    intro z hz
    have hs := im_div_nonneg_swap h (x + z) (by simpa)
    have hv : val f (x + z) = z ^ rootMultiplicity x f * val p (x + z) := by
      conv_lhs => rw [he]
      simp [val, eval₂_mul, eval₂_pow, eval₂_sub]
    rwa [hv, mul_div_assoc] at hs
  obtain ⟨hm, hs⟩ := hr ht
  rw [hm, pow_one] at he
  exact ⟨p, he, by rw [← inv_div]; exact inv_pos.mpr hs⟩

private theorem val_inv_frac (p : P) {z : ℂ} (hz : z ≠ 0) :
    val p z⁻¹ = val p.reverse z * (z⁻¹) ^ p.natDegree := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  simpa [val, invOf_eq_inv] using (eval₂_reverse_mul_pow Complex.ofRealHom z⁻¹ p).symm

private theorem val_reverse_zero_frac (p : P) : val p.reverse 0 = (p.leadingCoeff : ℂ) := by
  simpa [← coeff_zero_eq_eval_zero] using val_real_frac p.reverse 0

theorem degree_le_of_ratio {f g : P} (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff)
    (h : ∀ z : ℂ, 0 < z.im → (val g z / val f z).im ≤ 0) :
    g.natDegree ≤ f.natDegree := by
  by_contra! hn
  let m := g.natDegree - f.natDegree
  let F := fun z : ℂ => (-1 : ℂ) ^ m * (val f.reverse (-z) / val g.reverse (-z))
  have hc (q : P) : ContinuousAt (fun z : ℂ => val q.reverse (-z)) 0 :=
    ((val_cont_frac _).comp continuous_neg).continuousAt
  have hF : ContinuousAt F 0 :=
    ((hc f).div (hc g) (by simpa [val_reverse_zero_frac] using hg.ne')).const_mul _
  have h0 : F 0 = ↑((-1 : ℝ) ^ m * (f.leadingCoeff / g.leadingCoeff)) := by
    simp [F, val_reverse_zero_frac]
  have hne := mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
    (div_pos hf hg).ne'
  have hr := linear_of_upper (Nat.sub_pos_of_lt hn) hF h0 hne
  have ht : ∀ z : ℂ, 0 < z.im → 0 ≤ (z ^ m * F z).im := by
    intro z hz
    have hz' : -z ≠ 0 := neg_ne_zero.mpr (by intro e; simp [e] at hz)
    have hs := im_div_nonneg_swap h (-z)⁻¹ (by
      rw [Complex.inv_im, Complex.neg_im, neg_neg]
      exact div_pos hz (Complex.normSq_pos.mpr hz'))
    have he : g.natDegree = f.natDegree + m := by unfold m; omega
    rw [val_inv_frac _ hz', val_inv_frac _ hz', he, pow_add, ← mul_assoc, div_mul_eq_div_div,
      mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero hz'))] at hs
    unfold F
    rw [← mul_assoc, ← mul_pow, mul_neg_one]
    rw [inv_pow, div_inv_eq_mul, mul_comm] at hs
    exact hs
  obtain ⟨hm, hs⟩ := hr ht
  change m = 1 at hm
  rw [hm, pow_one, neg_one_mul] at hs
  exact (neg_neg_of_pos (div_pos hf hg)).not_ge hs.le

def Deletions (f g : P) : Prop :=
  ∃ (s : ℝ) (T : Finset ℝ) (p : ℝ → P) (c : ℝ → ℝ),
    (∀ x ∈ T, f = (X - C x) * p x ∧ 0 < c x) ∧
    g = C s * f + ∑ x ∈ T, C (c x) * p x

theorem Deletions.mul_left {f g : P} (h : Deletions f g) (a : P) :
    Deletions (a * f) (a * g) := by
  obtain ⟨s, T, p, c, hp, he⟩ := h
  refine ⟨s, T, fun x => a * p x, c, fun x hx => ⟨?_, (hp x hx).2⟩, ?_⟩
  · rw [(hp x hx).1]; ring
  · rw [he, mul_add, Finset.mul_sum, mul_left_comm a (C s)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem interpolate_deletions {f g : P} (hf : f ≠ 0) (hs : f.Splits)
    (hd : g.natDegree ≤ f.natDegree)
    (hp : ∀ x, f.IsRoot x → ∃ p : P, f = (X - C x) * p ∧ 0 < g.eval x / p.eval x) :
    Deletions f g := by
  classical
  let T := f.roots.toFinset
  have ht (x) : x ∈ T ↔ f.IsRoot x := Multiset.mem_toFinset.trans (mem_roots hf)
  choose! p he hc using hp
  let c := fun x => g.eval x / (p x).eval x
  have hn (x) (hx : f.IsRoot x) : (p x).eval x ≠ 0 := by
    intro h
    simpa [h] using hc x hx
  have hT : T.card = f.natDegree := by
    rw [hs.natDegree_eq_card_roots]
    apply Multiset.toFinset_card_of_nodup
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_cases hx : f.IsRoot x
    · have hne := he x hx ▸ hf
      rw [he x hx, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C,
        rootMultiplicity_eq_zero (show ¬(p x).IsRoot x from hn x hx)]
      simp
    · rw [rootMultiplicity_eq_zero hx]; simp
  let s := g.coeff f.natDegree / f.leadingCoeff
  refine ⟨s, T, p, c, fun x hx => ⟨he x ((ht x).mp hx), hc x ((ht x).mp hx)⟩, ?_⟩
  let q := g - (C s * f + ∑ x ∈ T, C (c x) * p x)
  have hdp (x) (hx : x ∈ T) : (C (c x) * p x).natDegree < f.natDegree := by
    have he' := he x ((ht x).mp hx)
    have hp' : p x ≠ 0 := right_ne_zero_of_mul (he' ▸ hf)
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [he', natDegree_mul (X_sub_C_ne_zero _) hp', natDegree_X_sub_C]
    omega
  have hdq : q.natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le hd ((natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_le _ _)
        (natDegree_sum_le_of_forall_le _ _ fun x hx => (hdp x hx).le))))
  have htop : q.coeff f.natDegree = 0 := by
    unfold q
    rw [coeff_sub, coeff_add, finsetSum_coeff, Finset.sum_eq_zero
      (fun i hi => coeff_eq_zero_of_natDegree_lt (hdp i hi)), add_zero,
      coeff_C_mul, coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hf), sub_self]
  have hq : q = 0 := by
    by_contra hne
    have hlt : q.natDegree < f.natDegree := hdq.lt_of_ne fun e =>
      leadingCoeff_ne_zero.mpr hne (by rwa [← e, coeff_natDegree] at htop)
    apply hne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q
      (show Function.Injective (fun x : T => (x : ℝ)) from Subtype.val_injective)
    · intro x
      have hx : f.eval x.val = 0 := (ht x).mp x.property
      unfold q
      rw [eval_sub, eval_add, eval_mul, hx, mul_zero, zero_add, eval_finsetSum,
        Finset.sum_eq_single_of_mem x.val x.property, eval_mul, eval_C,
        show c x = g.eval x.val / (p x).eval x.val from rfl, div_mul_cancel₀ _ (hn x hx), sub_self]
      intro y hy hyx
      have he' := he y ((ht y).mp hy)
      rw [he', eval_mul, eval_sub, eval_X, eval_C] at hx
      rw [eval_mul, (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hyx.symm), mul_zero]
    · rwa [Fintype.card_coe, hT]
  exact sub_eq_zero.mp hq

theorem deletions_of_ratio {f g : P} (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff)
    (hs : f.Splits) (h : ∀ z : ℂ, 0 < z.im → (val g z / val f z).im ≤ 0) :
    Deletions f g := by
  have hne := leadingCoeff_ne_zero.mp hf.ne'
  by_cases hroot : ∃ x : ℝ, f.IsRoot x ∧ g.IsRoot x
  · obtain ⟨x, hx, hy⟩ := hroot
    obtain ⟨p, rfl⟩ := dvd_iff_isRoot.mpr hx
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hy
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at hf hg
    have hp := hs.of_dvd hne (dvd_mul_left p (X - C x))
    have hr : ∀ z : ℂ, 0 < z.im → (val q z / val p z).im ≤ 0 := by
      intro z hz
      have hv : val (X - C x) z ≠ 0 := by
        rw [val, eval₂_sub, eval₂_X, eval₂_C]
        apply sub_ne_zero.mpr
        intro e
        change z = (x : ℂ) at e
        simp [e] at hz
      specialize h z hz
      unfold val at *
      rwa [eval₂_mul, eval₂_mul, mul_div_mul_left _ _ hv] at h
    exact (deletions_of_ratio hf hg hp hr).mul_left _
  · apply interpolate_deletions hne hs (degree_le_of_ratio hf hg h)
    exact fun x hx => simple_pole hne h hx (fun hy => hroot ⟨x, hx, hy⟩)
termination_by f.natDegree
decreasing_by
  rw [show f = (X - C x) * p by assumption, natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul hne),
    natDegree_X_sub_C]
  omega

theorem Good.deletions {f g : P} (hf : Good f) (hg : Good g) (hp : Pencil f g) :
    Deletions f g := by
  refine deletions_of_ratio (hf.1 _ le_rfl) (hg.1 _ le_rfl) ?_ (hf.pencil_iff.mp hp)
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have hev := isRoot_of_mem_roots hz
  change (f.map Complex.ofRealHom).eval z = 0 at hev
  rw [eval_map] at hev
  refine ⟨z.re, ?_⟩
  simpa [(hf.2 z hev).1] using z.re_add_im
end Fisk
