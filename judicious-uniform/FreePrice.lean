module

public import Reduced
public import Pivot

@[expose] public section

/-! Appendix A in the original displacement coordinates. The two ratios
are h and L/N. Keeping s and t unscaled makes W here equal to xW in the
paper. No bound on the maximum admissible final-hub weight is needed. -/
noncomputable section
namespace TwoColours.Reduced

def quotient (n : ℕ) (ρ s t : ℝ) :=
  ((1-(1-ρ*t)^n) / ((1+ρ*s)^n-1)) * (s/t)

def gap (h s t f : ℝ) :=
  1/(1-s)+f/s - h*(1/(1+t)-f/t)

def freePrice (n : ℕ) (ρ s t f : ℝ) :=
  let h := quotient n 1 t s
  let J := quotient (n+1) ρ s t
  (max 0 (Real.sqrt (1-ρ*t) - Real.sqrt ((J+ρ*s)*h)))^2 /
    ((s+t*J)*gap h s t f)

variable {n m : ℕ} {ρ s t f : ℝ}

lemma quotient_pos (hn : 0 < n) (hr : 0 < ρ) (hs : 0 < s)
    (ht : 0 < t) (hu : ρ*t < 1) : 0 < quotient n ρ s t := by
  have h1 := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hu).le
    (sub_lt_self (1:ℝ) (mul_pos hr ht)) hn.ne')
  have h2 := sub_pos.mpr (one_lt_pow₀ (lt_add_of_pos_right 1 (mul_pos hr hs)) hn.ne')
  exact mul_pos (div_pos h1 h2) (div_pos hs ht)

lemma quotient_anti (hn : 0 < n) (hnm : n ≤ m) (hr : 0 < ρ) (hs : 0 < s)
    (ht : 0 < t) (hu : ρ*t < 1) : quotient m ρ s t ≤ quotient n ρ s t := by
  have hw := lt_add_of_pos_right (1:ℝ) (mul_pos hr hs)
  refine mul_le_mul_of_nonneg_right ?_ (div_pos hs ht).le
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ hw (hn.trans_le hnm).ne'))
    (sub_pos.mpr (one_lt_pow₀ hw hn.ne')),mul_comm (1-_^n)]
  exact crossed_chord (sub_pos.mpr hu) (sub_lt_self _ (mul_pos hr ht)) hw (hn.trans_le hnm) hnm

lemma quotient_one (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (hu : ρ*t < 1)
    (hr : 0 < ρ) : quotient n ρ s t ≤ 1 := by
  refine (quotient_anti (n := 1) (by decide) hn hr hs ht hu).trans_eq ?_
  simp only [quotient,pow_one,sub_sub_cancel,add_sub_cancel_left]
  field_simp

lemma gap_pos {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (hf : 0 ≤ f) : 0 < gap h s t f := by
  have h1 : 1 < 1/(1-s)+f/s :=
    lt_add_of_lt_of_nonneg ((one_lt_div (sub_pos.mpr hs')).mpr (by linarith)) (by positivity)
  have h2 : 1/(1+t)-f/t ≤ 1 :=
    (sub_le_self _ (div_nonneg hf ht.le)).trans ((div_le_one (by positivity)).mpr (by linarith))
  exact sub_pos.mpr (lt_of_le_of_lt ((mul_le_of_le_one_right hh.le h2).trans hh') h1)

/-- Exact odds ratio after cancellation of the common powers. -/
lemma split_price (_hn : 0 < n) (hr : 0 < ρ) (hs : 0 < s) (ht : 0 < t) (hu : ρ*t < 1)
    (X α f : ℝ) :
    let w := 1+ρ*s
    let u := 1-ρ*t
    let J := quotient (n+1) ρ s t
    price (1-1/w^(n+1)) (1/u-1+1/w^(n+1)*(1-u^n)) X α f =
      ((s*u)/(X+f) - t*(J+ρ*s)/(α-f))/(s+t*J) := by
  intro w u J
  let V := 1-1/w^(n+1)
  let U := 1/u-1+1/w^(n+1)*(1-u^n)
  let W := s+t*J
  have hw : 1 < w := lt_add_of_pos_right _ (mul_pos hr hs)
  have hw' := zero_lt_one.trans hw
  have hu0 : 0 < u := sub_pos.mpr hu
  have hu1 : u < 1 := sub_lt_self _ (mul_pos hr ht)
  have hv : 0 < V := sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hw (by omega)))
  have hv' : 0 < U := add_pos_of_pos_of_nonneg (sub_pos.mpr ((one_lt_div hu0).mpr hu1))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hu0.le hu1.le)))
  have hw2 : 0 < W := add_pos hs (mul_pos ht (quotient_pos (by omega) hr hs ht hu))
  have hz : 0 < w^(n+1)-1 := sub_pos.mpr (one_lt_pow₀ hw (by omega))
  have eq : W = s * (w^(n+1)-u^(n+1))/(w^(n+1)-1) := by
    change s+t*((1-u^(n+1))/(w^(n+1)-1)*(s/t)) = _
    field_simp
    ring
  have he : V*W = s*u*(V+U) := by
    unfold V U
    rw [eq,pow_succ u]
    field_simp
    ring
  have hf : U*W = t*(J+ρ*s)*(V+U) := by
    have e : W = s*u+t*(J+ρ*s) := by unfold W u; ring
    linarith only [he,congrArg (fun z => (V+U)*z) e]
  rw [price,div_eq_div_iff (add_pos hv hv').ne' hw2.ne']
  change (V/(X+f)-U/(α-f))*W = _
  simp only [sub_mul,div_mul_eq_mul_div,he,hf]

/-- Compare each candidate with a free price at a larger rank and
smaller slack. These replacements are valid simultaneously. -/
lemma relaxed {g h h' J J' T : ℝ} (hr : 0 < ρ)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (hu : ρ*t < 1)
    (hh : 0 < h') (hh' : h' ≤ 1) (hhe : h' ≤ h)
    (hJ : 0 < J') (hJe : J' ≤ J) (hT : 0 ≤ T)
    (hg : 0 ≤ g) (hgf : g ≤ f) (ha : 0 < 1/(1+t)-f/t+T) :
    ((1-ρ*t)/(1/(1-s)+f/s+h*T) - (J+ρ*s)/(1/(1+t)-f/t+T))/(s+t*J) ≤
      (max 0 (Real.sqrt (1-ρ*t) - Real.sqrt ((J'+ρ*s)*h')))^2 /
        ((s+t*J')*gap h' s t g) := by
  let Y := 1/(1+t)-g/t+T
  let X := gap h' s t g
  have h1 : 1/(1+t)-f/t+T ≤ Y :=
    add_le_add (sub_le_sub_left (div_le_div_of_nonneg_right hgf ht.le) _) le_rfl
  have h2 : X + h'*Y = 1/(1-s)+g/s+h'*T := by unfold X Y gap; ring
  have h3 : X + h'*Y ≤ 1/(1-s)+f/s+h*T := by
    rw [h2]
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hgf hs.le))
      (mul_le_mul_of_nonneg_right hhe hT)
  have hy : 0 < Y := ha.trans_le h1
  have hx : 0 < X := gap_pos hh hh' hs hs' ht hg
  have hp : 0 ≤ J'+ρ*s := by positivity
  have h4 := div_le_div_of_nonneg_left (sub_nonneg.mpr hu.le)
    (add_pos hx (mul_pos hh hy)) h3
  have h5 := (div_le_div_of_nonneg_left hp ha h1).trans
    (div_le_div_of_nonneg_right (add_le_add hJe (le_refl (ρ*s))) ha.le)
  have h6 := (sub_le_sub h4 h5).trans (free (sub_nonneg.mpr hu.le) hp hh hx hy)
  have hw : 0 < s+t*J' := by positivity
  have hw' := add_le_add (le_refl s) (mul_le_mul_of_nonneg_left hJe ht.le)
  refine (div_le_div_of_nonneg_right h6 (hw.trans_le hw').le).trans ?_
  rw [mul_comm (s+t*J'),div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (sq_nonneg _) hx.le) hw hw'

lemma normalize {M : ℝ} (hn : 0 < n) (hr : 0 < ρ) (hs : 0 < s)
    (ht : 0 < t) (hu : ρ*t < 1) :
    let w := 1+ρ*s
    let u := 1-ρ*t
    let X := s/(1-s) + M*((1-(1-s)^n)/n)
    let α := t/(1+t) + M*(((1+t)^n-1)/n)
    let T := M*((1+t)^n-1)/(n*t)
    let J := quotient (n+1) ρ s t
    let h := quotient n 1 t s
    price (1-1/w^(n+1)) (1/u-1+1/w^(n+1)*(1-u^n)) X α f =
      (u/(1/(1-s)+f/s+h*T)-(J+ρ*s)/(1/(1+t)-f/t+T))/(s+t*J) := by
  intro w u X α T J h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr (one_lt_pow₀ (lt_add_of_pos_right (1:ℝ) ht) hn.ne')
  have hx : X+f = s*(1/(1-s)+f/s+h*T) := by
    unfold X h T quotient
    rw [one_mul,one_mul]
    field_simp
    ring
  have hy : α-f = t*(1/(1+t)-f/t+T) := by
    unfold α T
    field_simp
    ring
  rw [split_price hn hr hs ht hu]
  rw [hx,hy,mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ ht.ne']

/-- The remaining search uses only the open domain of s and t. -/
def FreeBound (m : ℕ) (ρ g K : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → ρ*t < 1 → freePrice m ρ s t g ≤ K

theorem FreeBound.ceiling {g K : ℝ} (h : FreeBound m ρ g K)
    (hn : 0 < n) (hnm : n ≤ m) (hr : 0 < ρ) (hg : 0 ≤ g) (hgf : g ≤ f) :
    Ceiling n ρ f K := by
  intro s t M hs hs' ht hu hm _ w u X α ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr (one_lt_pow₀ (lt_add_of_pos_right (1:ℝ) ht) hn.ne')
  let T := M*((1+t)^n-1)/(n*t)
  have hT : 0 ≤ T := by unfold T; positivity
  have hy : α-f = t*(1/(1+t)-f/t+T) := by
    unfold α T
    field_simp
    ring
  have hα : 0 < 1/(1+t)-f/t+T := pos_of_mul_pos_right (hy ▸ sub_pos.mpr ha) ht.le
  have hmt := hn.trans_le hnm
  have ho : 1*s < 1 := by simpa using hs'
  rw [normalize (f := f) (M := M) hn hr hs ht hu]
  refine le_trans ?_ (h s t hs hs' ht hu)
  exact relaxed hr hs hs' ht hu (quotient_pos hmt zero_lt_one ht hs ho)
    (quotient_one hmt ht hs ho zero_lt_one) (quotient_anti hn hnm zero_lt_one ht hs ho)
    (quotient_pos (Nat.succ_pos m) hr hs ht hu)
    (quotient_anti (Nat.succ_pos n) (Nat.succ_le_succ hnm) hr hs ht hu) hT hg hgf hα

end TwoColours.Reduced
