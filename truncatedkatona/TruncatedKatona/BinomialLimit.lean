module
public import TruncatedKatona.BinomialWindow

@[expose] public section

open Real Filter TruncatedKatona
namespace KatonaLower

theorem scale_small (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, √((n:ℝ)*log n) ≤ a*n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (isLittleO_log_id_atTop.bound (sq_pos_of_pos ha))] with n hn
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (n:ℝ) * (a^2*n) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (by positivity)
    _ = _ := by ring

theorem scale_large (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, 4*√n ≤ e * √((n:ℝ)*log n) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop ((4/e)^2)] with n hn
  have hl : 4 ≤ e * √(log n) :=
    (div_le_iff₀' he).mp ((le_sqrt (by positivity) ((sq_nonneg _).trans hn)).mpr hn)
  rw [sqrt_mul (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg n)]

private theorem saving (a b : ℝ) (ha : 0 < a) (hb : b < 1/2) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ m →
      16*((t:ℝ)-1)*√n < exp (-16-b*log n)*m := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => exp ((1/2-b)*log n)) atTop atTop :=
    tendsto_exp_atTop.comp (h.const_mul_atTop (sub_pos.mpr hb))
  filter_upwards [h'.eventually_gt_atTop (16*((t:ℝ)-1)/(exp (-16)*a)),
    eventually_ge_atTop 1] with n hn hn' m hm
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hroot : exp (log n/2) = √n := by
    rw [← log_sqrt hn₀.le, exp_log (by positivity)]
  have he : exp ((1/2-b)*log n) = exp (-(b*log n))*√n := by
    rw [show (1/2-b)*log n = -(b*log n) + log n/2 by ring, exp_add, hroot]
  rw [div_lt_iff₀ (by positivity), he] at hn
  calc
    _ < _ := mul_lt_mul_of_pos_right hn (show 0 < √n by positivity)
    _ = exp (-16-b*log n)*(a*n) := by
      rw [sub_eq_add_neg (-16:ℝ) (b*log n), exp_add]
      linear_combination exp (-(b*log n))*exp (-16)*a * (sq_sqrt hn₀.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (exp_pos _).le

private theorem cost {a p c b n m : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hc : 0 < c) (ha : 0 < a) (ha' : 0 < 1-3*a)
    (hb : b = 2*p^2 / (1-3*a)) (hn : 1 ≤ n) (hm : m ≤ 2*a*n)
    (hs : √(n*log n) ≤ a*n) (hl : 4*√n ≤ (p-c)*√(n*log n)) :
    0 < (n-m)/2-c*√(n*log n)-4*√m ∧
    (c*√(n*log n)+4*√m)^2 ≤ b*log n*((n-m)/2-c*√(n*log n)-4*√m) := by
  have hn₀ : 0 < n := by linarith
  have hlog := log_nonneg hn
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hmn : m ≤ n := by nlinarith
  have hu : c*√(n*log n)+4*√m ≤ p*√(n*log n) := by
    linarith [sqrt_le_sqrt hmn]
  have hD : (1-3*a)*n/2 ≤ (n-m)/2-c*√(n*log n)-4*√m := by
    nlinarith [sqrt_nonneg (n*log n)]
  refine ⟨lt_of_lt_of_le (by positivity) hD, ?_⟩
  calc
    _ ≤ (p*√(n*log n))^2 := pow_le_pow_left₀ (by positivity) hu 2
    _ = b*log n*((1-3*a)*n/2) := by
      rw [mul_pow, sq_sqrt (by positivity : 0 ≤ n*log n), hb]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

private theorem core_choice (t : ℕ) (ht : 2 ≤ t) (a : ℝ)
    (ha : 0 < a) (ha' : 0 < 1-3*a) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, m ≤ n ∧ (∃ r, m = t+2*r) ∧
      a*n ≤ m ∧ (m:ℝ) ≤ 2*a*n ∧ 8 ≤ √m ∧ (t:ℝ)/2 < √m := by
  have h : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop (((t:ℝ)/2)^2), h.eventually_ge_atTop 64,
    h.eventually_ge_atTop t] with n ht' h₈ hn
  let r := ⌊a*n/2⌋₊
  let m := t + 2*r
  have e : (m:ℝ) = (t:ℝ) + 2*r := by unfold m; push_cast; rfl
  have hlo : a*n ≤ m := by
    have h₁ : a*n/2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hhi : (m:ℝ) ≤ 2*a*n := by
    have h₁ : (r:ℝ) ≤ a*n/2 := Nat.floor_le (by positivity)
    linarith
  refine ⟨m, ?_, ⟨r,rfl⟩, hlo, hhi, ?_, ?_⟩
  · exact_mod_cast (show (m:ℝ) ≤ n by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [le_sqrt (by norm_num) (by positivity)]
    linarith
  · exact (lt_sqrt (by positivity)).mpr (ht'.trans_le hlo)

theorem eventual_loss (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) (hc' : c < 1/2) :
    ∀ᶠ n : ℕ in atTop, ¬Wins n t ⌊((n:ℝ)+t)/2 + c*√((n:ℝ)*log n)⌋₊ := by
  obtain ⟨p,hcp,hp'⟩ := exists_between hc'
  have hp := hc.trans hcp
  let a := (1-4*p^2)/4
  let b := 2*p^2/(1-3*a)
  have ha : 0 < a := by unfold a; nlinarith
  have ha' : 0 < 1-3*a := by unfold a; nlinarith [sq_nonneg p]
  have hb : b < 1/2 := by
    unfold b
    rw [div_lt_iff₀ ha']
    unfold a
    nlinarith
  have hb₀ : 0 < b := by unfold b; positivity
  filter_upwards [core_choice t ht a ha ha', scale_small a ha, scale_large (p-c) (by linarith),
    saving a b ha hb t, eventually_ge_atTop t] with n hm hs hl hv hn
  obtain ⟨m,hmn,hmc,hlo,hhi,h₈,hmt⟩ := hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hD,hcost⟩ := cost hp hp' hc ha ha' (show b = _ from rfl) hn' hhi hs hl
  have hlog := log_nonneg hn'
  refine finite_loss n m t _ (c*√((n:ℝ)*log n)) (b*log n) ht hn hmn hmc h₈ hmt
    (by positivity) (by positivity) hD hcost ?_ (Nat.floor_le (by positivity)) (hv m hlo)
  apply Nat.le_floor
  have hcore : coreSize n t ≤ n := by unfold coreSize; omega
  have h₁ : (((coreSize n t + t)/2 : ℕ):ℝ) ≤ ((coreSize n t:ℝ)+t)/2 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := coreSize n t+t) (n := 2))
  have h₂ : (coreSize n t : ℝ) ≤ n := by exact_mod_cast hcore
  linarith [show 0 ≤ c*√((n:ℝ)*log n) by positivity]

end KatonaLower
