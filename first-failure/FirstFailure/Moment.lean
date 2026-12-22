module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-! Signs of intermediate moments of a signed density. -/
open MeasureTheory Set
namespace FirstFailure

lemma positiveIntegral {g : ℝ → ℝ} (hc : ContinuousOn g (Ioi 0))
    (hi : IntegrableOn g (Ioi 0)) (hn : ∀ x > 0, 0 ≤ g x) {x : ℝ}
    (hx : 0 < x) (h : 0 < g x) : 0 < ∫ y in Ioi 0, g y := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (show 0 ≤ᵐ[volume.restrict (Ioi 0)] g from
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hn y hy) hi,
    Measure.restrict_apply' measurableSet_Ioi, inter_comm]
  exact (hc.isOpen_inter_preimage isOpen_Ioi (isOpen_ne_fun continuous_id continuous_const)).measure_pos
    _ ⟨x,hx,h.ne'⟩

lemma secantSigns {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictConvexOn ℝ D f)
    {a b x : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) (hab : a < b)
    (fa : f a = 0) (fb : f b = 0) :
    (x < a → 0 < f x) ∧ (a < x → x < b → f x < 0) ∧ (b < x → 0 < f x) := by
  constructor
  · intro h
    have e := hf.slope_strict_mono_adjacent hx hb h hab
    rw [fa, fb, sub_self, zero_div, div_neg_iff] at e
    rcases e with e|e <;> linarith
  constructor
  · intro h k
    have e := hf.slope_strict_mono_adjacent ha hb h k
    rw [fa, fb, div_lt_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr k)] at e
    by_contra! q
    nlinarith [mul_nonneg q (sub_nonneg.mpr hab.le)]
  · intro h
    have e := hf.slope_strict_mono_adjacent ha hx hab h
    rw [fa, fb, sub_self, zero_div, div_pos_iff] at e
    rcases e with e|e <;> linarith

variable {g z f : ℝ → ℝ}

lemma zeroTilt (ig : IntegrableOn g (Ioi 0)) (iz : IntegrableOn (z*g) (Ioi 0))
    (mg : ∫ x in Ioi 0, g x = 0) (mz : ∫ x in Ioi 0, (z*g) x = 0)
    (c : ℝ) : IntegrableOn (fun x => (z x-c)*g x) (Ioi 0) ∧
      ∫ x in Ioi 0, (z x-c)*g x = 0 := by
  simp only [sub_mul]
  exact ⟨iz.sub (ig.const_mul c), by
    change (∫ x in Ioi 0, (z*g) x - c*g x) = 0
    rw [integral_sub iz (ig.const_mul c), integral_const_mul, mg, mul_zero, sub_zero]
    exact mz⟩

lemma momentComparison {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hab : a < b)
    (gl : ∀ x > 0, x < a → 0 < g x)
    (gm : ∀ x, a < x → x < b → g x < 0)
    (gr : ∀ x, b < x → 0 < g x)
    (cg : ContinuousOn g (Ioi 0)) (cz : ContinuousOn z (Ioi 0))
    (zp : ∀ x > 0, 0 < z x) (za : StrictAntiOn z (Ioi 0))
    (ig : IntegrableOn g (Ioi 0)) (iz : IntegrableOn (z*g) (Ioi 0))
    (ip : IntegrableOn (fun x => (z x)^p*g x) (Ioi 0))
    (mg : ∫ x in Ioi 0, g x = 0) (mz : ∫ x in Ioi 0, (z*g) x = 0) :
    ∫ x in Ioi 0, (z x)^p*g x < 0 := by
  have hb := ha.trans hab
  have hba := za ha hb hab
  let m := ((z a)^p-(z b)^p)/(z a-z b)
  let c := (z b)^p-m*z b
  let F := fun u : ℝ => m*u+c-u^p
  have Fb : F (z b) = 0 := by unfold F c; ring
  have Fa : F (z a) = 0 := by
    have e : m*(z a-z b) = (z a)^p-(z b)^p := div_mul_cancel₀ _ (sub_pos.mpr hba).ne'
    unfold F c
    linarith
  have hf : StrictConvexOn ℝ (Ici 0) F := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy hxy u v hu hv huv
    have e := (Real.strictConcaveOn_rpow hp hp').2 hx hy hxy hu hv huv
    simp only [F, smul_eq_mul] at *
    linarith [congrArg (fun t : ℝ => t*c) huv]
  have sg (x : ℝ) (hx : 0 < x) := secantSigns hf (zp b hb).le (zp a ha).le (zp x hx).le hba Fb Fa
  have hn : ∀ x > 0, 0 ≤ F (z x)*g x := by
    intro x hx
    rcases lt_trichotomy x a with h|rfl|h
    · exact (mul_pos ((sg x hx).2.2 (za hx ha h)) (gl x hx h)).le
    · simp [Fa]
    rcases lt_trichotomy x b with k|rfl|k
    · exact (mul_pos_of_neg_of_neg ((sg x hx).2.1 (za hx hb k) (za ha hx h)) (gm x h k)).le
    · simp [Fb]
    exact (mul_pos ((sg x hx).1 (za hb hx k)) (gr x k)).le
  have cf : ContinuousOn (fun x => F (z x)*g x) (Ioi 0) :=
    (((continuousOn_const.mul cz).add continuousOn_const).sub
      (cz.rpow_const (fun x hx => Or.inl (zp x hx).ne'))).mul cg
  have E : (fun x => F (z x)*g x) =
      fun x => (m*(z*g) x+c*g x) - (z x)^p*g x := by
    funext x
    simp only [F, Pi.mul_apply]
    ring
  obtain ⟨x,h,k⟩ := exists_between hab
  have hx := ha.trans h
  have e := mul_pos_of_neg_of_neg ((sg x hx).2.1 (za hx hb k) (za ha hx h)) (gm x h k)
  have i := (iz.const_mul m).add (ig.const_mul c)
  simp only [Pi.add_def] at i
  have q := positiveIntegral cf (by rw [E]; exact i.sub ip) hn hx e
  rw [E, integral_sub i ip, integral_add (iz.const_mul m) (ig.const_mul c),
    integral_const_mul, integral_const_mul, mg, mz] at q
  linarith

lemma bothSigns (cg : ContinuousOn g (Ioi 0)) (ig : IntegrableOn g (Ioi 0))
    (mg : ∫ x in Ioi 0, g x = 0) {x : ℝ} (hx : 0 < x) (h : g x ≠ 0) :
    (∃ y > 0, g y < 0) ∧ (∃ y > 0, 0 < g y) := by
  constructor
  · by_contra! q
    exact (positiveIntegral cg ig q hx (lt_of_le_of_ne (q x hx) h.symm)).ne' mg
  · by_contra! q
    have e := positiveIntegral (g := fun y => -g y) cg.neg ig.neg
      (fun y hy => neg_nonneg.mpr (q y hy)) hx (neg_pos.mpr (lt_of_le_of_ne (q x hx) h))
    rw [integral_neg, mg, neg_zero] at e
    exact lt_irrefl _ e

lemma betweenZero {x y : ℝ} (hc : ContinuousOn g (Ioi 0))
    (hx : 0 < x) (hy : 0 < y) (h : g x * g y < 0) :
    ∃ c, x < c ∧ c < y ∧ g c = 0 ∨ y < c ∧ c < x ∧ g c = 0 := by
  have aux (a b : ℝ) (ha : 0 < a) (hab : a < b) (hs : g a*g b < 0) :
      ∃ c, a < c ∧ c < b ∧ g c = 0 := by
    have hh := hc.mono (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
    have he : (0 : ℝ) ∈ g '' Icc a b := by
      rcases mul_neg_iff.mp hs with e|e
      · exact intermediate_value_Icc' hab.le hh ⟨e.2.le,e.1.le⟩
      · exact intermediate_value_Icc hab.le hh ⟨e.1.le,e.2.le⟩
    obtain ⟨c,⟨ha',hb'⟩,e⟩ := he
    refine ⟨c,ha'.lt_of_ne ?_,hb'.lt_of_ne ?_,e⟩ <;> rintro rfl <;> simp [e] at hs
  rcases lt_trichotomy x y with h'|rfl|h'
  · obtain ⟨c,hc'⟩ := aux x y hx h' h
    exact ⟨c, Or.inl hc'⟩
  · nlinarith
  obtain ⟨c,hc'⟩ := aux y x hy h' (by rwa [mul_comm])
  exact ⟨c, Or.inr hc'⟩

lemma twoRoots (cg : ContinuousOn g (Ioi 0)) (cz : ContinuousOn z (Ioi 0))
    (za : StrictAntiOn z (Ioi 0))
    (ig : IntegrableOn g (Ioi 0)) (iz : IntegrableOn (z*g) (Ioi 0))
    (mg : ∫ x in Ioi 0, g x = 0) (mz : ∫ x in Ioi 0, (z*g) x = 0)
    {w : ℝ} (hw : 0 < w) (gw : g w ≠ 0) :
    ∃ a b, 0 < a ∧ a < b ∧ g a = 0 ∧ g b = 0 := by
  obtain ⟨⟨x,hx,gx⟩,⟨y,hy,gy⟩⟩ := bothSigns cg ig mg hw gw
  obtain ⟨c,hc⟩ := betweenZero cg hx hy (mul_neg_of_neg_of_pos gx gy)
  have cp : 0 < c := by rcases hc with q|q <;> linarith
  have gc : g c = 0 := by tauto
  have xc : x ≠ c := by rintro rfl; linarith
  obtain ⟨it,mt⟩ := zeroTilt ig iz mg mz (z c)
  obtain ⟨⟨l,hl,gl⟩,⟨r,hr,gr⟩⟩ := bothSigns ((cz.sub continuousOn_const).mul cg) it mt hx
    (mul_ne_zero (sub_ne_zero.mpr (fun e => xc (za.injOn hx cp e))) gx.ne)
  have left (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (uc : u < c) (vc : v < c)
      (h : g u * g v < 0) : ∃ a b, 0 < a ∧ a < b ∧ g a = 0 ∧ g b = 0 := by
    obtain ⟨d,hd⟩ := betweenZero cg hu hv h
    refine ⟨d,c,?_,?_,?_,gc⟩ <;> rcases hd with q|q <;> linarith
  have right (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (uc : c < u) (vc : c < v)
      (h : g u * g v < 0) : ∃ a b, 0 < a ∧ a < b ∧ g a = 0 ∧ g b = 0 := by
    obtain ⟨d,hd⟩ := betweenZero cg hu hv h
    refine ⟨c,d,cp,?_,gc,?_⟩ <;> rcases hd with q|q <;> linarith
  rcases hc with q|q
  · rcases mul_pos_iff.mp gr with e|e
    · exact left x r hx hr q.1 (za.lt_iff_gt cp hr |>.mp (sub_pos.mp e.1))
        (mul_neg_of_neg_of_pos gx e.2)
    · exact right r y hr hy (za.lt_iff_gt hr cp |>.mp (sub_neg.mp e.1)) q.2.1
        (mul_neg_of_neg_of_pos e.2 gy)
  · rcases mul_neg_iff.mp gl with e|e
    · exact left l y hl hy (za.lt_iff_gt cp hl |>.mp (sub_pos.mp e.1)) q.1
        (mul_neg_of_neg_of_pos e.2 gy)
    · exact right x l hx hl q.2.1 (za.lt_iff_gt hl cp |>.mp (sub_neg.mp e.1))
        (mul_neg_of_neg_of_pos gx e.2)

end FirstFailure
