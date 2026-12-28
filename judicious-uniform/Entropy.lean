module

public import ExpChord

@[expose] public section

open Real
noncomputable section
namespace TwoColours.Entropy

lemma lower {A L F : ℝ} (hl : 0 < L) (he : L-1-log L ≤ F) :
    L*(1-exp (-A)) ≤ F+A := by
  have h := log_le_sub_one_of_pos (mul_pos hl (exp_pos (-A)))
  rw [log_mul hl.ne' (exp_pos _).ne',log_exp] at h
  linarith

lemma left {A L M P : ℝ} (ha : 0 < A) (hl : 1 ≤ L) (hm : 0 ≤ M)
    (hp : (L+M)*(1-exp (-A)) ≤ P) :
    (exp A-1)*(L/P-1) ≤ L/(L+M) := by
  have hl' := zero_lt_one.trans_le hl
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hg := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  have h1 := div_le_div_of_nonneg_left hl'.le (mul_pos (by positivity) ht) hp
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) hg.le).trans ?_
  rw [exp_neg,show 1-(exp A)⁻¹ = (exp A-1)/exp A by field_simp]
  field_simp
  nlinarith only [mul_nonneg hm hg.le]

lemma right {A L M Q : ℝ} (ha : 0 < A) (hl : 1 ≤ L) (hm : 0 ≤ M)
    (hq : 0 < Q) (hb : Q ≤ (1+M)*(exp A-1)) :
    L/(L+M) ≤ (1-exp (-A))*(1+L/Q) := by
  have hl' := zero_lt_one.trans_le hl
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hg := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  have h1 := div_le_div_of_nonneg_left hl'.le hq
    (hb.trans (mul_le_mul_of_nonneg_right (add_le_add hl le_rfl) hg.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) h1) ht.le)
  rw [exp_neg,show 1-(exp A)⁻¹ = (exp A-1)/exp A by field_simp]
  field_simp
  nlinarith only [mul_nonneg hm hg.le]

lemma balance {A B C L M P Q V U : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (hl : 1 ≤ L) (hm : 0 ≤ M)
    (hp : (L+M)*(1-exp (-A)) ≤ P) (hq : 0 < Q) (hq' : Q ≤ (1+M)*(exp B-1))
    (hv : 0 ≤ V) (hv' : V ≤ C*(exp A-1)) (hu : C*(1-exp (-B)) ≤ U) :
    V*(L/P-1) ≤ U*(1+L/Q) := by
  have hl' := zero_lt_one.trans_le hl
  refine le_trans (b := C*(L/(L+M))) ?_ ?_
  · rcases le_total (L/P-1) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hv h).trans (by positivity)
    refine (mul_le_mul_of_nonneg_right hv' h).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (left ha hl hm hp) hc.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (right hb hl hm hq hq') hc.le


lemma price_of_balance {L N X f α V U : ℝ} (hl : 0 < L) (hn : 0 < N)
    (hv : 0 < V+U)
    (h : V*(L/(N*(X+f))-1) ≤ U*(1+L/(N*(α-f)))) :
    price V U X α f ≤ N/L := by
  rw [price,div_le_div_iff₀ hv hl]
  have he (x : ℝ) : N*(L/(N*x)) = L*(1/x) := by
    rw [div_eq_mul_inv,mul_inv]
    field_simp
  have hh := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_left_comm N V,mul_left_comm N U,mul_sub,mul_add N 1,he,he] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

/-- A lower approximation to the entropy root suffices. The scale N
can be any number above both n and nρ. -/
theorem ceiling {n : ℕ} {ρ f N L : ℝ} (hn : 0 < n) (hr : 0 < ρ)
    (hf : 0 ≤ f) (hN : (n:ℝ) ≤ N) (hρ : n*ρ ≤ N)
    (hl : 1 ≤ L) (he : L-1-log L ≤ N*f) :
    Ceiling n ρ f (N/L) := by
  intro s t M hs hs' ht ht' hm _ w u X α ha
  let V := 1-1/w^(n+1)
  let U := 1/u-1+1/w^(n+1)*(1-u^n)
  have hw : 1 < w := lt_add_of_pos_right _ (mul_pos hr hs)
  have hw' := zero_lt_one.trans hw
  have hu : 0 < u := sub_pos.mpr ht'
  have hu' : u < 1 := sub_lt_self _ (mul_pos hr ht)
  have hv : 0 < V := sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hw (by omega)))
  have hu0 : 0 < U := add_pos_of_pos_of_nonneg (sub_pos.mpr ((one_lt_div hu).mpr hu'))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hu.le hu'.le)))
  have hn' := lt_of_lt_of_le (by exact_mod_cast hn : (0:ℝ) < n) hN
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨h1,h2⟩ := displacements hn hN hs hs' ht hm
  have hp : (L+M)*(1-exp (-(N*s))) ≤ N*(X+f) := by
    unfold X
    linarith only [lower (A := N*s) hl' he,h1]
  have hq : N*(α-f) ≤ (1+M)*(exp (N*t)-1) := by
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ hf) hn'.le).trans h2
  obtain ⟨h3,h4⟩ := weighted_z hr.le hn' hρ hs ht ht'
  have hz := balance (mul_pos hn' hs) (mul_pos hn' ht) (by positivity) hl hm hp
    (mul_pos hn' (sub_pos.mpr ha)) hq (mul_nonneg (pow_nonneg hw'.le n) hv.le) h3 h4
  refine price_of_balance hl' hn' (add_pos hv hu0) ?_
  rw [mul_assoc,mul_assoc] at hz
  exact (mul_le_mul_iff_right₀ (pow_pos hw' n)).mp hz

end TwoColours.Entropy
