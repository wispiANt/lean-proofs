module

public import LogBound

@[expose] public section

open Real Set TwoColours
noncomputable section
namespace AllColours.Large

def tilt0 (r : ℕ) (a b p : ℝ) :=
  let w := (b/(1-p))^r
  w / ((w+a/b-1)/(a/b))

def budget (r : ℕ) (a b p : ℝ) :=
  if p ≤ a then √(tau0 r a b p) else tau0 r a b p

variable {r : ℕ} {a b p L : ℝ} {C : Clock r} {D : Rates}

structure Split (a b : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  sum : a+b = 1
  lo : 4/3 ≤ a/b
  hi : a/b ≤ 2

namespace Split
variable (s : Split a b)
include s

lemma floor : 4/7 ≤ a := by
  have h := (le_div_iff₀ s.hb).mp s.lo
  linarith [s.sum]

lemma top : a ≤ 2/3 := by
  have h := (div_le_iff₀ s.hb).mp s.hi
  linarith [s.sum]

lemma budget_spec (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    budget r a b p ∈ Ioc (0:ℝ) 1 ∧ tau0 r a b p ≤ budget r a b p := by
  have h := budget0 s.ha s.hb s.sum s.lo hp r
  unfold budget
  split
  · have h1 := sqrt_pos.mpr h.1
    have h2 := sq_sqrt h.1.le
    exact ⟨⟨h1,by nlinarith [h.2]⟩,by nlinarith [h.1,h.2]⟩
  · exact ⟨h,le_rfl⟩

lemma canonical_eq (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 ≤ tilt0 r a b p ∧
    potential r b (tilt0 r a b) p = tau0 r a b p * (a/p)^r ∧
    tilt0 r a b p = a/b-(a/b-1)*potential r b (tilt0 r a b) p := by
  have ha := s.ha
  have hb := s.hb
  have hq := sub_pos.mpr hp.2
  have hp' := hp.1
  have hw : 0 < (b/(1-p))^r := by positivity
  have hd : 0 < (b/(1-p))^r+a/b-1 := by linarith [s.lo]
  have he : potential r b (tilt0 r a b) p = 1 / (((b/(1-p))^r+a/b-1)/(a/b)) := by
    unfold potential multiplier tilt0
    dsimp only
    rw [div_pow]
    field_simp
  rw [he]
  unfold tilt0 tau0
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · rw [div_pow p,div_pow a p]
    field_simp
  · have ht := div_pos ha hb
    rw [div_eq_iff (div_pos hd ht).ne',sub_mul,mul_assoc,one_div,inv_mul_cancel₀ (div_pos hd ht).ne',
      mul_div_cancel₀ _ ht.ne']
    ring

lemma tilt_ok (hc : C.τ = budget r a b) (hd : D.H = tilt0 r a b) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 ≤ D.H p ∧ a/b-(a/b-1)*y C a p ≤ D.H p ∧ potential r b D.H p ≤ y C a p := by
  obtain ⟨hn,he,ht⟩ := s.canonical_eq r hp
  have h : potential r b (tilt0 r a b) p ≤ y C a p := by
    rw [he,y,hc]
    exact mul_le_mul_of_nonneg_right (s.budget_spec r hp).2 (pow_nonneg (div_pos s.ha hp.1).le _)
  rw [hd]
  exact ⟨hn,ht.ge.trans' (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by linarith [s.lo])) _),h⟩

lemma ratio_est (hc : C.τ = budget r a b) (hd : D.H = tilt0 r a b) (hp : p ∈ Ioo (0:ℝ) 1) :
    let u := r * max (a-p) 0 / b
    ratio C D a b p ∈ Icc (0:ℝ) 1 ∧ ratio C D a b p ≤ 2*exp (-u/4) ∧
      9/256 * min (u^2) u ≤ -log (C.τ p) := by
  intro u
  obtain ⟨h0,h1⟩ := budget0 s.ha s.hb s.sum s.lo hp r
  have hz := pow_pos (div_pos s.ha hp.1) r
  have he : ratio C D a b p = tau0 r a b p / budget r a b p := by
    rw [ratio,hd,(s.canonical_eq r hp).2.1,y,hc,mul_div_mul_right _ _ hz.ne']
  rw [he,hc]
  have hb := (s.budget_spec r hp).1
  refine ⟨⟨(div_pos h0 hb.1).le,(div_le_one hb.1).mpr (s.budget_spec r hp).2⟩,?_⟩
  unfold budget u
  split
  next h =>
    rw [max_eq_left (sub_nonneg.mpr h),show tau0 r a b p / √(tau0 r a b p) =
      √(tau0 r a b p) by rw [div_eq_iff (sqrt_pos.mpr h0).ne',← sq,sq_sqrt h0.le]]
    exact sqrt_bounds s.ha s.hb s.sum s.lo s.hi hp h r
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),div_self h0.ne']
    norm_num
    exact log_nonpos h0.le h1

theorem flat (hL : 32 ≤ L) (hr : L^2 = r)
    (hc : C.τ = budget r a b) (hd : D.H = tilt0 r a b) (hprice : D.R = price C)
    (clock : ∀ p ∈ Ioo (0:ℝ) 1, C.h p = max (a+b/(r*L)) p)
    (cut : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p → ∀ k, 1 ≤ k → k ≤ r-1 → D.z k p = 1-C.h p) :
    Flat C D a b L :=
  of_entropy s.floor s.top s.hb s.sum hL hr hprice clock cut fun _ hp _ => s.ratio_est hc hd hp

end Split
end AllColours.Large
